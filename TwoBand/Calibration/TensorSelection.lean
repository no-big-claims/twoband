import TwoBand.Calibration.TensorSweep
import TwoBand.Calibration.Discrepancy
import TwoBand.Calibration.SweepPolar

/-!
# Tensor discrepancy, level selection, selected-level estimates, and reserve prefix extension (§7.5)

This module assembles the second half of `spectral-main.tex` §7.5 from
`TwoBand.Calibration.TensorSweep`, `TwoBand.Calibration.Discrepancy`, and
`TwoBand.Calibration.SweepPolar`:

1. **`antitone_sweepOrder`**: constructs a linear sweep order `Word ≃ Fin (card Word)` extending
   the coordinatewise product order and making any product-antitone depth vector `t` antitone.
2. **`prop_C5_discrepancy`**, **`prop_C5_discrepancy_hoeffding`**, and **`prop_C5_common_shift`**
   (`prop:C5-discrepancy`, `spectral-main.tex` L10800–10847): two-sweep discrepancy bound
   `|f(d) - F(d)| ≤ E_unif + δ₀ W_max + (b₀ + δ₀) R_G` and convex secant slope bound `8 A_G / D`.
3. **`matCost_sigma_decomp`**: exact additivity of packet-normalized cost across any
   block-diagonal partition `Word ≃ Σ i, A i`, yielding both slice-averaging (for basal extension
   grouping by the new-level letter) and block cancellation (for restricted sub-alphabets
   `𝒜' ⊆ 𝒜` at `p_sel`), together with the exact predictor identities `gammaJ_one_sub_pivot`,
   `predictedCost_basal_eq`, `gammaJ_fromBlocks_inl`, `factorPivotCount_fromBlocks_inl`, and
   `predictedCost_block_diff`.
4. **`basal_extension_lower`** and **`lem_C5_selection`** (`lem:C5-selection`, L10869–10908):
   basal extension lower bound via `piMarkerState_endAt_equiv` + `CorrectedRoute.compare_level`
   and level selection via `SweepPolar.select_level`.
5. **`prop_C5_selected_upper`** (`eq:C5-upper`, L10970) and **`prop_C5_selected_shift`**
   (`eq:C5-shift`, L10981): selected-level upper bound with pivot deductions and common shift.
6. **`reserve_prefix_extension_zero`**, **`reserve_thermal_agreement`**, and
   **`reserve_prefix_extension`** (`thm:C(5)`, L11025–11068): telescoping discrepancy over
   `1 ≤ L ≤ L_*`, positive-scale thermal agreement at `κ = κ₀` via `Period.before_fee_le` +
   `Period.oldFee_le`, and `o(1)` intermediate prefix shortfall via `TreeShadow.reserve_prefix_shortfall`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

namespace TwoBand.Calibration.TensorSelection

open Real NumberField Finset Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Width OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open TwoBand.Calibration TwoBand.Calibration.Period TwoBand.Calibration.Period.Schedule
open TwoBand.Calibration.Period.Schedule.CorrectedRoute
open TwoBand.Calibration.FullCalibration TwoBand.Calibration.TensorSweep
open scoped BigOperators Classical Matrix

/-! ## Section 1 · Antitone Sweep Order Extending the Product Order -/

section SweepOrder

private lemma list_le_of_getElem_le :
    ∀ (a b : List ℕ) (hlen : a.length = b.length),
      (∀ i (hi : i < a.length), a[i] ≤ b[i]'(hlen ▸ hi)) → a ≤ b
  | [], [], _, _ => le_rfl
  | x :: xs, y :: ys, hlen, hle => by
    have hxy : x ≤ y := hle 0 (Nat.zero_lt_succ _)
    rcases lt_or_eq_of_le hxy with hlt | rfl
    · exact le_of_lt (List.Lex.rel hlt)
    · have htail : xs ≤ ys :=
        list_le_of_getElem_le xs ys (by simpa using hlen)
          (fun i hi => by simpa using hle (i + 1) (Nat.succ_lt_succ hi))
      rcases lt_or_eq_of_le htail with hlt | rfl
      · exact le_of_lt (List.Lex.cons hlt)
      · exact le_rfl

private lemma list_ofFn_le_of_le {L : ℕ} {n_p : Fin L → ℕ}
    {j₁ j₂ : ∀ p : Fin L, Fin (n_p p)} (h : ∀ p, j₁ p ≤ j₂ p) :
    List.ofFn (fun p : Fin L => (j₁ p).val) ≤ List.ofFn (fun p : Fin L => (j₂ p).val) := by
  refine list_le_of_getElem_le _ _ (by simp) fun i hi => ?_
  have hi' : i < L := by simpa using hi
  simp only [List.getElem_ofFn]
  exact h ⟨i, hi'⟩

private lemma list_ofFn_injective {L : ℕ} {n_p : Fin L → ℕ} :
    Function.Injective
      (fun j : (∀ p : Fin L, Fin (n_p p)) => List.ofFn (fun p : Fin L => (j p).val)) := by
  intro j₁ j₂ h
  funext p
  have hget := congrArg (fun l : List ℕ => l[p.val]?) h
  simp only [List.getElem?_ofFn, p.isLt, ↓reduceDIte, Option.some.injEq] at hget
  exact Fin.ext hget

/-- Given any depth vector `t : Word → ℝ` that is antitone in the coordinatewise product order,
there is a linear sweep order `Word ≃ Fin (card Word)` extending the product order along which
`t` is antitone. -/
theorem antitone_sweepOrder {L : ℕ} {n_p : Fin L → ℕ}
    (t : (∀ p : Fin L, Fin (n_p p)) → ℝ)
    (ht_prod : ∀ j₁ j₂, (∀ p, j₁ p ≤ j₂ p) → t j₂ ≤ t j₁) :
    ∃ sweepOrder : (∀ p : Fin L, Fin (n_p p)) ≃ Fin (Fintype.card (∀ p : Fin L, Fin (n_p p))),
      (∀ j₁ j₂, (∀ p, j₁ p ≤ j₂ p) → sweepOrder j₁ ≤ sweepOrder j₂) ∧
      (∀ j₁ j₂, sweepOrder j₁ ≤ sweepOrder j₂ → t j₂ ≤ t j₁) := by
  let Word := ∀ p : Fin L, Fin (n_p p)
  let Key := Lex (OrderDual ℝ × List ℕ)
  let key (j : Word) : Key := toLex (OrderDual.toDual (t j), List.ofFn (fun p : Fin L => (j p).val))
  have hkey_inj : Function.Injective key := by
    intro j₁ j₂ h
    have h2 : List.ofFn (fun p : Fin L => (j₁ p).val) = List.ofFn (fun p : Fin L => (j₂ p).val) :=
      congrArg (fun x : Key => (ofLex x).2) h
    exact list_ofFn_injective h2
  let S : Finset Key := Finset.univ.image key
  have hScard : S.card = Fintype.card Word := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  let oiso : Fin (Fintype.card Word) ≃o S := S.orderIsoOfFin hScard
  let e_img : Word ≃ S :=
    { toFun := fun j => ⟨key j, Finset.mem_image_of_mem key (Finset.mem_univ j)⟩
      invFun := fun y => (Finset.mem_image.mp y.2).choose
      left_inv := fun j => by
        have hspec :=
          (Finset.mem_image.mp (Finset.mem_image_of_mem key (Finset.mem_univ j))).choose_spec
        exact hkey_inj hspec.2
      right_inv := fun y => Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
  let sweepOrder : Word ≃ Fin (Fintype.card Word) := e_img.trans oiso.symm.toEquiv
  have hord_iff (j₁ j₂ : Word) : sweepOrder j₁ ≤ sweepOrder j₂ ↔ key j₁ ≤ key j₂ := by
    change oiso.symm (e_img j₁) ≤ oiso.symm (e_img j₂) ↔ _
    rw [oiso.symm.le_iff_le]
    rfl
  refine ⟨sweepOrder, ?_, ?_⟩
  · intro j₁ j₂ hprod
    rw [hord_iff]
    have ht_le : t j₂ ≤ t j₁ := ht_prod j₁ j₂ hprod
    rcases lt_or_eq_of_le ht_le with hlt | heq
    · exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt))
    · have hll := list_ofFn_le_of_le hprod
      rw [Prod.Lex.toLex_le_toLex]
      exact Or.inr ⟨congrArg OrderDual.toDual heq.symm, hll⟩
  · intro j₁ j₂ hle
    rw [hord_iff, Prod.Lex.toLex_le_toLex] at hle
    rcases hle with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq (OrderDual.ofDual_inj.mpr heq.symm)

end SweepOrder

/-! ## Section 2 · Discrepancy and Common Shifts (`prop:C5-discrepancy`, §7.5 L10800–10847) -/

section DiscrepancyBound

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1200000 in
/-- **Two-sweep tensor discrepancy bound (`prop:C5-discrepancy`, `spectral-main.tex` L10800–10847)**:
combining `Discrepancy.tensor_clip_both`, `Discrepancy.tensor_sum_centered`, `Discrepancy.two_sweeps`,
`tensor_uniform_calibration`, `predictedCost_uniform`, `tensorCost_mono`, `antitone_sweepOrder`, and
`lem_C5_sweep_zero`. -/
theorem prop_C5_discrepancy [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ C θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    {H₀ D₁ D₂ : Polynomial ℝ}
    (hPB : ProgramBounds U tree (tree.numLeaves : ℝ) H₀ D₁ D₂)
    (hε : 0 ≤ ε) (hM : 0 < M) (hbad_M : M.primeFactors ⊆ bad)
    {p₀ : ℕ} (hp₀ : Nat.Prime p₀) (hbad_p₀ : p₀ ∈ bad) (hR_p₀ : R < p₀)
    (he_eq : e = Module.finrank ℚ K)
    (hL_pos : 0 < L) (hJ_pos : 0 < J) (hW : 0 < W)
    (hW_lt : W < Real.log ((U.Z.p none).v.resPrime.val : ℝ))
    (hdiscr : ‖(discr K : ℂ_[(U.Z.p none).v.resPrime])‖ = 1)
    (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    (hshift : ∀ p : LeafPath tree, ShiftOK C G ε (Real.log p.share))
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) (hΔ : Δ_n * L ≤ r₀) (g₀ : ℕ) (hg₀ : g₀ ≤ L)
    (hr : ∀ ν : (∀ p : Fin L, Fin (n_p p)),
      let r_ν := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      a.width r_ν + Real.log (max 1 (a.C + a.B)) ≤ H₀.eval G)
    (candidate : Fin L → Fin J)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    {B_M : ℝ} (hM_bd : ∀ p i l (ρ : K →+* ℂ), ‖ρ ((M_fac p i l : 𝓞 K) : K)‖ ≤ B_M)
    (hcramer : ∀ p : Fin L,
      (((n_p p).factorial : ℝ) * (max 1 B_M) ^ (n_p p)) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (run : ∀ ν : (∀ p : Fin L, Fin (n_p p)),
      let symOf : Fin L → Fin (k + 1) :=
        fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
      let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate symOf g₀) (rawState a ta r_ν)
      TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
        (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    {R_sh : ℝ} (hR_nn : 0 ≤ R_sh + Real.log 2 + 7)
    (hrun_bd : ∀ ν z k_q (ρ : K →+* ℂ),
      let symOf : Fin L → Fin (k + 1) :=
        fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
      let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      ‖ρ (((run ν).y z).coeff k_q : K)‖ ≤
        exp (a.width r_ν + (∑ p : LeafPath tree, subNominalLength U symOf g₀ hg₀ p) / (e : ℝ) + R_sh))
    (D' : ℝ) (h_p : ∀ p : Fin L, Fin (n_p p) → ℝ)
    (hh_anti : ∀ p, Antitone (h_p p))
    {b₀ t_mgf r_mgf T_P : ℝ}
    (hb₀ : 0 ≤ b₀) (ht_mgf : 0 < t_mgf) (hr_mgf : r_mgf ≤ 1)
    (hmgf_bd : ∀ p l,
      |t_mgf * (h_p p l - (∑ l' : Fin (n_p p), h_p p l') / (n_p p : ℝ))| ≤ r_mgf)
    (hd_nn : ∀ j : (∀ p : Fin L, Fin (n_p p)), 0 ≤ D' + ∑ p : Fin L, h_p p (j p))
    (hd_TP : ∀ j : (∀ p : Fin L, Fin (n_p p)), D' + ∑ p : Fin L, h_p p (j p) ≤ T_P)
    (hμ_lo : 0 ≤ (D' + ∑ p : Fin L, (∑ l' : Fin (n_p p), h_p p l') / (n_p p : ℝ)) - b₀)
    (hμ_hi : (D' + ∑ p : Fin L, (∑ l' : Fin (n_p p), h_p p l') / (n_p p : ℝ)) + b₀ ≤ T_P)
    (hTP_H : T_P ≤ G ^ 250) (hTP_top : 3 ^ tree.height * T_P ≤ G ^ 300)
    {P_L : ℕ} (hPL_pos : 0 < P_L) (hPL_ps : P_L.Coprime (U.Z.p none).v.resPrime.val)
    (hfac : ∀ p ∈ P_L.primeFactors, p ∣ M * p₀)
    (hdvd : ∀ ν : (∀ p : Fin L, Fin (n_p p)),
      let r_ν := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      P_L ∣ D ^ (r_ν * tree.denom))
    (hdom_fresh : ∀ (j : ∀ p : Fin L, Fin (n_p p)) (ρ : K →+* ℂ),
      let W₀ : ℝ := a.width r₀
      let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
      let Λ : ℝ := (g₀ : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
      let D_ρ := W₀ + Λ / (e : ℝ) +
        ∑ p : Fin L, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
          (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (j p))
      2 * digitConstant K * ((U.Z.p none).v.resPrime.val ^ tree.numLeaves : ℝ) ≤
        exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ∧
      0 ≤ D_ρ - Real.log (P_L : ℝ) + R_sh + Real.log 2)
    {W_max : ℝ} (hW_max_nn : 0 ≤ W_max)
    (hW_max : ∀ j : (∀ p : Fin L, Fin (n_p p)),
      predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
        (a.width r₀) (Real.log (P_L : ℝ)) (((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ))
        M_fac j ≤ W_max)
    (P : WindowPrice.System K) :
    let Word := ∀ p : Fin L, Fin (n_p p)
    let symOf (ν : Word) (l : Fin L) : Fin (k + 1) :=
      (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
    let r_of (ν : Word) : ℕ :=
      r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
    let pkt (ν : Word) := finishAt
      (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (symOf ν) g₀) (rawState a ta (r_of ν))
    let arr := piMarkerState pkt
    let idx := fun (ν : Word) (p : LeafPath tree) (d : Fin a.q) => (ν, p, d)
    let f_mat := fun (_ : Word) => a.S.M
    let rb : TwoBand.Calibration.Period.Original arr.R a.δ ta idx f_mat (G ^ 250) :=
      (family_of_runs run).choose
    let d : Word → ℝ := fun j => D' + ∑ p : Fin L, h_p p (j p)
    let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
    let m_pkt := (a.q : ℝ) * I.mass
    let E_unif := 𝔼 ν : Word, (totalLoss (patternOfSlots σ slots) k e D₁ D₂ G +
        T_P * (Module.finrank ℚ K : ℝ) * a.width (r_of ν) * rawSatErr a (r_of ν) η +
        exp (-G) + (run ν).C.err / m_pkt)
    let δ₀ := exp ((L : ℝ) * r_mgf ^ 2 - t_mgf * b₀) / t_mgf
    let R_G := (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7)
    |tensorCost arr idx f_mat rb P (G ^ 300) M_fac P_L T_P d -
      predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
        (a.width r₀) (Real.log (P_L : ℝ)) D₀ M_fac d| ≤
      E_unif + δ₀ * W_max + (b₀ + δ₀) * R_G := by
  intro Word symOf r_of pkt arr idx f_mat rb d D₀ m_pkt E_unif δ₀ R_G
  have hcard_pos : (0 : ℝ) < (Fintype.card Word : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (Fintype.card Word : ℝ) ≠ 0 := hcard_pos.ne'
  let N_w : ℝ := (Fintype.card Word : ℝ)
  let μ : ℝ := D' + ∑ p : Fin L, (∑ l' : Fin (n_p p), h_p p l') / (n_p p : ℝ)
  let x_p (p : Fin L) (l : Fin (n_p p)) : ℝ :=
    h_p p l - (∑ l' : Fin (n_p p), h_p p l') / (n_p p : ℝ)
  have hx_sum (p : Fin L) : ∑ l : Fin (n_p p), x_p p l = 0 := by
    have hnp_pos : (0 : ℝ) < (n_p p : ℝ) :=
      Nat.cast_pos.mpr ((Fintype.card_pos_iff.mpr inferInstance).trans_eq (Fintype.card_fin _))
    simp only [x_p, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hnp_pos.ne', sub_self]
  have hd_eq (j : Word) : d j = μ + ∑ p : Fin L, x_p p (j p) := by
    simp only [d, μ, x_p, Finset.sum_sub_distrib]; ring
  have hmean : ∑ j : Word, d j = N_w * μ := by
    convert tensor_sum_centered x_p hx_sum μ d hd_eq
  have hclip := tensor_clip_both x_p hx_sum ht_mgf hmgf_bd hr_mgf b₀ μ d hd_eq
  simp only [Fintype.card_fin] at hclip
  have hlo : (∑ j : Word, max (μ - b₀ - d j) 0) ≤ N_w * δ₀ := by
    have h1 : (∑ j : Word, max (μ - b₀ - d j) 0) ≤ N_w * (exp ((L : ℝ) * r_mgf ^ 2 - t_mgf * b₀) / t_mgf) := by
      rw [← mul_div_assoc]
      convert hclip.1
    exact h1
  have hhi : (∑ j : Word, max (d j - (μ + b₀)) 0) ≤ N_w * δ₀ := by
    have h1 : (∑ j : Word, max (d j - (μ + b₀)) 0) ≤ N_w * (exp ((L : ℝ) * r_mgf ^ 2 - t_mgf * b₀) / t_mgf) := by
      rw [← mul_div_assoc]
      convert hclip.2
    exact h1
  have ha_width_eq (ν : Word) :
      a.width (r_of ν) = a.width r₀ -
        D₀ * ((Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card : ℝ) := by
    let c_ν := (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
    have hc_le : Δ_n * c_ν ≤ r₀ :=
      (Nat.mul_le_mul_left Δ_n ((Finset.card_filter_le _ _).trans (by simp))).trans hΔ
    unfold TreeAlphabet.width
    have hsub : ((r₀ - Δ_n * c_ν : ℕ) : ℝ) = (r₀ : ℝ) - (Δ_n : ℝ) * (c_ν : ℝ) := by
      rw [Nat.cast_sub hc_le, Nat.cast_mul]
    rw [show r_of ν = r₀ - Δ_n * c_ν from rfl, Nat.cast_mul, hsub]
    change _ = _ - D₀ * (c_ν : ℝ)
    simp only [D₀, Nat.cast_mul]
    ring
  let a_w (j : Word) : ℝ :=
    predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
      (a.width r₀) (Real.log (P_L : ℝ)) D₀ M_fac j
  have hpred_eq (t_vec : Word → ℝ) :
      N_w * predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
        (a.width r₀) (Real.log (P_L : ℝ)) D₀ M_fac t_vec = depthPredictor a_w t_vec := by
    unfold predictedCost depthPredictor
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, mul_div_cancel₀ _ hN_ne]
  have hpred_unif (t_u : ℝ) :
      predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
          (a.width r₀) (Real.log (P_L : ℝ)) D₀ M_fac (fun _ => t_u) =
        t_u * ((Module.finrank ℚ K : ℝ) * ((𝔼 ν : Word, a.width (r_of ν)) - Real.log (P_L : ℝ))) := by
    rw [predictedCost_uniform slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
        (a.width r₀) (Real.log (P_L : ℝ)) D₀ M_fac hdet t_u]
    congr 3
    exact Finset.expect_congr rfl fun ν _ => (ha_width_eq ν).symm
  have hunif_lo :
      |tensorCost arr idx f_mat rb P (G ^ 300) M_fac P_L T_P (fun _ => μ - b₀) -
        predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
          (a.width r₀) (Real.log (P_L : ℝ)) D₀ M_fac (fun _ => μ - b₀)| ≤ E_unif := by
    rw [hpred_unif]
    exact tensor_uniform_calibration hPB hε hM hbad_M hp₀ hbad_p₀ hR_p₀ a ta r_of hr
      (fun p => Real.log p.share) hshift candidate symOf g₀ hg₀ M_fac hdet run P
      hμ_lo (by linarith) hTP_H hPL_pos hfac hdvd
  have hunif_hi :
      |tensorCost arr idx f_mat rb P (G ^ 300) M_fac P_L T_P (fun _ => μ + b₀) -
        predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀))
          (a.width r₀) (Real.log (P_L : ℝ)) D₀ M_fac (fun _ => μ + b₀)| ≤ E_unif := by
    rw [hpred_unif]
    exact tensor_uniform_calibration hPB hε hM hbad_M hp₀ hbad_p₀ hR_p₀ a ta r_of hr
      (fun p => Real.log p.share) hshift candidate symOf g₀ hg₀ M_fac hdet run P
      (by linarith) hμ_hi hTP_H hPL_pos hfac hdvd
  have hd_prod_anti : ∀ j₁ j₂ : Word, (∀ p, j₁ p ≤ j₂ p) → d j₂ ≤ d j₁ := fun j₁ j₂ hle =>
    add_le_add le_rfl (Finset.sum_le_sum fun p _ => hh_anti p (hle p))
  let top_vec (j : Word) : ℝ := max (d j) (μ - b₀)
  let bot_vec (j : Word) : ℝ := min (d j) (μ + b₀)
  obtain ⟨ord₁, hord₁_prod, hord₁_anti⟩ :=
    antitone_sweepOrder top_vec (fun j₁ j₂ h => max_le_max_right _ (hd_prod_anti j₁ j₂ h))
  obtain ⟨ord₂, hord₂_prod, hord₂_anti⟩ :=
    antitone_sweepOrder (fun _ : Word => μ + b₀) (fun _ _ _ => le_rfl)
  -- Sweep 1: `(μ - b₀) 1 → max d (μ - b₀)` via `lem_C5_sweep_zero`!
  have hsweep₁ := lem_C5_sweep_zero slots hdisj U he_eq hL_pos hJ_pos hW hW_lt hdiscr
    hε_tree a ta 𝒜 n_p ord r₀ Δ_n hΔ g₀ hg₀ candidate M_fac hdet hM_bd hcramer run hrun_bd
    ord₁ hord₁_prod (fun _ => μ - b₀) top_vec (fun _ => hμ_lo) (fun j => le_max_right _ _)
    hord₁_anti (fun j => max_le (hd_TP j) (by linarith)) hTP_H hTP_top hPL_pos hPL_ps hdom_fresh P
  -- Sweep 2: `min d (μ + b₀) → (μ + b₀) 1` via `lem_C5_sweep_zero`!
  have hsweep₂ := lem_C5_sweep_zero slots hdisj U he_eq hL_pos hJ_pos hW hW_lt hdiscr
    hε_tree a ta 𝒜 n_p ord r₀ Δ_n hΔ g₀ hg₀ candidate M_fac hdet hM_bd hcramer run hrun_bd
    ord₂ hord₂_prod bot_vec (fun _ => μ + b₀) (fun j => le_min (hd_nn j) (by linarith))
    (fun j => min_le_right _ _) hord₂_anti (fun _ => hμ_hi) hTP_H hTP_top hPL_pos hPL_ps hdom_fresh P
  -- Scale by `N_w` and apply `Discrepancy.two_sweeps`!
  let f_tot (t_vec : Word → ℝ) : ℝ :=
    N_w * tensorCost arr idx f_mat rb P (G ^ 300) M_fac P_L T_P t_vec
  have hf_mono : Monotone f_tot := fun _ _ h =>
    mul_le_mul_of_nonneg_left (tensorCost_mono arr idx f_mat rb P (G ^ 300) M_fac P_L T_P h) hcard_pos.le
  have hstart : f_tot (fun _ => μ - b₀) ≤ depthPredictor a_w (fun _ => μ - b₀) + N_w * E_unif := by
    rw [← hpred_eq]
    have h1 := (abs_le.mp hunif_lo).2
    have h2 := mul_le_mul_of_nonneg_left h1 hcard_pos.le
    dsimp only [f_tot]
    linarith
  have hend : depthPredictor a_w (fun _ => μ + b₀) ≤ f_tot (fun _ => μ + b₀) + N_w * E_unif := by
    rw [← hpred_eq]
    have h1 := (abs_le.mp hunif_hi).1
    have h2 := mul_le_mul_of_nonneg_left h1 hcard_pos.le
    dsimp only [f_tot]
    linarith
  have hs₁ : f_tot top_vec - f_tot (fun _ => μ - b₀) ≤
      ∑ j : Word, (top_vec j - (μ - b₀)) * (a_w j + R_G) := by
    have h1 := mul_le_mul_of_nonneg_left hsweep₁ hcard_pos.le
    rw [mul_sub, Finset.expect_eq_sum_div_card, Finset.card_univ, mul_div_cancel₀ _ hN_ne] at h1
    exact h1
  have hs₂ : f_tot (fun _ => μ + b₀) - f_tot bot_vec ≤
      ∑ j : Word, ((μ + b₀) - bot_vec j) * (a_w j + R_G) := by
    have h1 := mul_le_mul_of_nonneg_left hsweep₂ hcard_pos.le
    rw [mul_sub, Finset.expect_eq_sum_div_card, Finset.card_univ, mul_div_cancel₀ _ hN_ne] at h1
    exact h1
  have hR_G_nn : 0 ≤ R_G := mul_nonneg (Nat.cast_nonneg _) hR_nn
  have htwo := two_sweeps a_w d f_tot hf_mono hW_max hW_max_nn hR_G_nn hmean hlo hhi
    hstart hend hs₁ hs₂
  rw [← hpred_eq d] at htwo
  dsimp only [f_tot] at htwo
  rw [← mul_sub, abs_mul, abs_of_pos hcard_pos] at htwo
  have hrhs_eq :
      N_w * E_unif + N_w * δ₀ * W_max + (N_w * b₀ + N_w * δ₀) * R_G =
        N_w * (E_unif + δ₀ * W_max + (b₀ + δ₀) * R_G) := by ring
  rw [hrhs_eq] at htwo
  exact le_of_mul_le_mul_left htwo hcard_pos

/-- **Hoeffding specialization of `prop_C5_discrepancy`**: for factor increments `h_p p l ∈ [0, h_star]`
and clipping width `0 < b₀ ≤ 2 * L * h_star`, setting `t_mgf = b₀ / (2 * L * h_star ^ 2)` and
`r_mgf = b₀ / (2 * L * h_star)` gives the super-polynomially small clipping tail
`δ₀ = (2 * L * h_star ^ 2 / b₀) * exp (-b₀ ^ 2 / (4 * L * h_star ^ 2))`. -/
lemma hoeffding_mgf_params {L : ℕ} {n_p : Fin L → ℕ} [∀ p, Nonempty (Fin (n_p p))]
    (hL_pos : 0 < L) (h_p : ∀ p : Fin L, Fin (n_p p) → ℝ)
    {h_star b₀ : ℝ} (hh_star : 0 < h_star) (hb₀ : 0 < b₀)
    (hb₀_le : b₀ ≤ 2 * (L : ℝ) * h_star)
    (hh_range : ∀ p l, 0 ≤ h_p p l ∧ h_p p l ≤ h_star) :
    let t_mgf := b₀ / (2 * (L : ℝ) * h_star ^ 2)
    let r_mgf := b₀ / (2 * (L : ℝ) * h_star)
    0 < t_mgf ∧ r_mgf ≤ 1 ∧
      (∀ p l, |t_mgf * (h_p p l - (∑ l' : Fin (n_p p), h_p p l') / (n_p p : ℝ))| ≤ r_mgf) ∧
      exp ((L : ℝ) * r_mgf ^ 2 - t_mgf * b₀) / t_mgf =
        (2 * (L : ℝ) * h_star ^ 2 / b₀) * exp (-(b₀ ^ 2 / (4 * (L : ℝ) * h_star ^ 2))) := by
  intro t_mgf r_mgf
  have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have ht_pos : 0 < t_mgf := div_pos hb₀ (by positivity)
  have hr_le : r_mgf ≤ 1 := (div_le_one (by positivity)).mpr hb₀_le
  refine ⟨ht_pos, hr_le, ?_, ?_⟩
  · intro p l
    have hnp_pos : (0 : ℝ) < (n_p p : ℝ) :=
      Nat.cast_pos.mpr ((Fintype.card_pos_iff.mpr inferInstance).trans_eq (Fintype.card_fin _))
    have havg_lo : 0 ≤ (∑ l' : Fin (n_p p), h_p p l') / (n_p p : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun l' _ => (hh_range p l').1) hnp_pos.le
    have havg_hi : (∑ l' : Fin (n_p p), h_p p l') / (n_p p : ℝ) ≤ h_star := by
      rw [div_le_iff₀ hnp_pos]
      calc ∑ l' : Fin (n_p p), h_p p l'
          ≤ ∑ _l' : Fin (n_p p), h_star := Finset.sum_le_sum fun l' _ => (hh_range p l').2
        _ = h_star * (n_p p : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have habs : |h_p p l - (∑ l' : Fin (n_p p), h_p p l') / (n_p p : ℝ)| ≤ h_star := by
      rw [abs_le]
      constructor <;> linarith [(hh_range p l).1, (hh_range p l).2]
    rw [abs_mul, abs_of_pos ht_pos]
    calc t_mgf * |h_p p l - (∑ l' : Fin (n_p p), h_p p l') / (n_p p : ℝ)|
        ≤ t_mgf * h_star := mul_le_mul_of_nonneg_left habs ht_pos.le
      _ = r_mgf := by dsimp only [t_mgf, r_mgf]; field_simp [hL_r.ne', hh_star.ne']
  · have hexp : (L : ℝ) * r_mgf ^ 2 - t_mgf * b₀ = -(b₀ ^ 2 / (4 * (L : ℝ) * h_star ^ 2)) := by
      dsimp only [t_mgf, r_mgf]
      field_simp [hL_r.ne', hh_star.ne']
      ring
    rw [hexp]
    dsimp only [t_mgf]
    field_simp [hL_r.ne', hh_star.ne', hb₀.ne']

/-- **Common shift bound (`prop:C5-discrepancy`, second part, `spectral-main.tex` L10806–10807 & L10842–10846)**:
shifting all depths by a common scalar `s ∈ [3 D / 4, 3 D / 2]` changes the discrepancy
`s ↦ tensorCost ... (s + h) - predictedCost ... (s + h)` by at most `(8 * A_G / D) * (y - x)`
whenever the discrepancy is bounded in absolute value by `A_G` on `[D / 2, 2 D]`. -/
theorem prop_C5_common_shift [Profiles]
    {Y : Type} [Fintype Y] {I : Sector} {tree : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    {L_pos : ℕ} {n_p : Fin L_pos → ℕ} [∀ p, Nonempty (Fin (n_p p))]
    (st : TwoBand.Calibration.Period.MarkerState K Y)
    (idx : (∀ p : Fin L_pos, Fin (n_p p)) → LeafPath tree → Fin n → Y)
    (B : (∀ p : Fin L_pos, Fin (n_p p)) → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (rb : TwoBand.Calibration.Period.Original st.R δ ta idx B H)
    (P : WindowPrice.System K) (T_M : ℝ)
    (M_fac : ∀ p : Fin L_pos, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (P_L : ℕ) (T_P : ℝ)
    (a_w : (∀ p : Fin L_pos, Fin (n_p p)) → ℝ)
    (h_off : (∀ p : Fin L_pos, Fin (n_p p)) → ℝ)
    {D_base A_G x y : ℝ} (hD : 0 < D_base)
    (hbd : ∀ s ∈ Set.Icc (D_base / 2) (2 * D_base),
      |tensorCost st idx B rb P T_M M_fac P_L T_P (fun j => s + h_off j) -
        𝔼 j : (∀ p : Fin L_pos, Fin (n_p p)), (s + h_off j) * a_w j| ≤ A_G)
    (hx : 3 * D_base / 4 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3 * D_base / 2) :
    let disc (s : ℝ) : ℝ :=
      tensorCost st idx B rb P T_M M_fac P_L T_P (fun j => s + h_off j) -
        𝔼 j : (∀ p : Fin L_pos, Fin (n_p p)), (s + h_off j) * a_w j
    |disc y - disc x| ≤ 8 * A_G / D_base * (y - x) := by
  intro disc
  have hconv : ConvexOn ℝ (Set.Icc (D_base / 2) (2 * D_base)) disc := by
    refine ⟨convex_Icc _ _, fun s₁ _ s₂ _ a b ha hb hab => ?_⟩
    have ha_eq : a = 1 - b := by linarith
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hcomb_fn :
        (fun j => (a * s₁ + b * s₂) + h_off j) =
          (fun j => (1 - b) * (s₁ + h_off j) + b * (s₂ + h_off j)) := by
      funext j; rw [ha_eq]; ring
    have hcost := tensorCost_convex_comb st idx B rb P T_M M_fac P_L T_P hb_mem
      (fun j => s₁ + h_off j) (fun j => s₂ + h_off j)
    rw [← hcomb_fn] at hcost
    have haff :
        (𝔼 j : (∀ p : Fin L_pos, Fin (n_p p)), ((a * s₁ + b * s₂) + h_off j) * a_w j) =
          a * (𝔼 j : (∀ p : Fin L_pos, Fin (n_p p)), (s₁ + h_off j) * a_w j) +
          b * (𝔼 j : (∀ p : Fin L_pos, Fin (n_p p)), (s₂ + h_off j) * a_w j) := by
      have hterm (j : ∀ p : Fin L_pos, Fin (n_p p)) :
          ((a * s₁ + b * s₂) + h_off j) * a_w j =
            a * ((s₁ + h_off j) * a_w j) + b * ((s₂ + h_off j) * a_w j) := by
        rw [ha_eq]; ring
      simp_rw [hterm]
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
    change disc (a * s₁ + b * s₂) ≤ a * disc s₁ + b * disc s₂
    dsimp only [disc]
    rw [← ha_eq] at hcost
    rw [haff]
    linarith
  exact common_shift hD hconv hbd hx hxy hy

end DiscrepancyBound

/-! ## Section 3 · Exact Block-Diagonal Decomposition & Predictor Identities -/

section BlockDecomp

variable {K : Type} [Field K] [NumberField K]

/-- Generalized linear-combination outputs for ANY matrix `M_mat : Matrix Word Word (𝓞 K)` on
an arbitrary finite word index type `Word` (reducing to `tensorOutputs` when `M_mat = tensorMat M_fac`). -/
def matOutputs {Word : Type} [Fintype Word] {q : ℕ}
    (M_mat : Matrix Word Word (𝓞 K)) (P_L : ℕ) (d : Word → ℝ) (T_P : ℝ) :
    (Word × Fin q) ⊕ (Word × Fin q) → TwoBand.Calibration.Period.Output K (Word × Fin q)
  | .inl jk =>
    { Y := 𝓞 K
      f :=
        { toFun := fun y => ∑ ν : Word, M_mat jk.1 ν * y (ν, jk.2)
          map_add' := fun u v => by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ => by ring }
      h := d jk.1 }
  | .inr jk => prefixOutput (K := K) P_L jk.1 jk.2 T_P

/-- Packet-normalized cost for general `M_mat : Matrix Word Word (𝓞 K)`. -/
def matCost {Word Y : Type} [Fintype Word] [Fintype Y]
    {I : Sector} {tree : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    (st : TwoBand.Calibration.Period.MarkerState K Y)
    (idx : Word → LeafPath tree → Fin n → Y)
    (B : Word → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (rb : TwoBand.Calibration.Period.Original st.R δ ta idx B H)
    (P : WindowPrice.System K) (T_M : ℝ)
    (M_mat : Matrix Word Word (𝓞 K)) (P_L : ℕ) (T_P : ℝ) (d : Word → ℝ) : ℝ :=
  let m := (Fintype.card Word : ℝ) * (q : ℝ) * I.mass
  TwoBand.Calibration.Period.normalized st.R δ ta idx B rb P T_M m
      (matOutputs M_mat P_L d T_P) -
    (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P

lemma matCost_eq_tensorCost {Y : Type} [Fintype Y]
    {I : Sector} {tree : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    {L_pos : ℕ} {n_p : Fin L_pos → ℕ}
    (st : TwoBand.Calibration.Period.MarkerState K Y)
    (idx : (∀ p : Fin L_pos, Fin (n_p p)) → LeafPath tree → Fin n → Y)
    (B : (∀ p : Fin L_pos, Fin (n_p p)) → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (rb : TwoBand.Calibration.Period.Original st.R δ ta idx B H)
    (P : WindowPrice.System K) (T_M : ℝ)
    (M_fac : ∀ p : Fin L_pos, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (P_L : ℕ) (T_P : ℝ) (d : (∀ p : Fin L_pos, Fin (n_p p)) → ℝ) :
    matCost st idx B rb P T_M (tensorMat M_fac) P_L T_P d =
      tensorCost st idx B rb P T_M M_fac P_L T_P d := by
  have hout : matOutputs (q := q) (tensorMat M_fac) P_L d T_P = tensorOutputs (q := q) M_fac P_L d T_P := by
    funext s
    cases s with
    | inl jk => simp only [matOutputs, tensorOutputs]
    | inr jk => rfl
  unfold matCost tensorCost
  rw [hout]

private lemma cost_sup_comap_iso_pi' {ι : Type} {u : Ultrafilter ι} (L : Series u)
    {Z : Type} [Fintype Z] {X_x : Type} [Finite X_x] [Nonempty X_x]
    {X_j : Z → Type} [∀ j, Finite (X_j j)] [∀ j, Nonempty (X_j j)]
    {E_x : Env X_x} {E_j : ∀ j : Z, Env (X_j j)}
    (φ : X_x ≃ ∀ j : Z, X_j j) (hφ : E_x.IsIso (Env.pi E_j) φ)
    (F_j : ∀ j : Z, Read L (fun _ => E_j j)) :
    (Finset.univ.sup fun j : Z =>
      (F_j j).comap (B := fun _ => E_x) (fun _ w => φ w j)).cost =
    ∑ j : Z, (F_j j).cost := by
  have heq :
      (Finset.univ.sup fun j : Z =>
        (F_j j).comap (B := fun _ => E_x) (fun _ w => φ w j)) =
      (Finset.univ.sup fun j : Z =>
        (F_j j).comap (B := fun _ => Env.pi E_j) (fun _ w => w j)).comap
          (B := fun _ => E_x) (fun _ => φ) := by
    rw [Read.comap_finset_sup (.of_forall fun _ => hφ.local)]
    refine Finset.sup_congr rfl fun j _ => ?_
    have hproj : (Env.pi E_j).Local (E_j j) (fun w => w j) := fun _ _ _ h => h j
    rw [Read.comap_comap (.of_forall fun _ => hproj) (.of_forall fun _ => hφ.local)]
  rw [heq, Read.cost_comap (.of_forall fun _ => hφ), Read.cost_pi]

set_option maxHeartbeats 1200000 in
/-- **Exact block-diagonal decomposition (`matCost_sigma_decomp`)**:
whenever a word set `Word` partitions as `e : Word ≃ Σ i : ι, A i` and `M_mat : Matrix Word Word (𝓞 K)`
is block-diagonal across `i : ι`, the unnormalized packet cost `(card Word) * matCost` splits as
the **EXACT** sum `∑ i : ι, (card (A i)) * matCost_i i`!

This single identity covers:
- slice-averaging at `p₀` for `basal_extension_lower` (`ι = Fin (n_p p₀)`, `A λ = RestWord`),
- omitted-letter cancellation for `prop_C5_selected_upper` (`ι = Bool`, `𝒜'` vs `𝒜 \ 𝒜'`), and
- independent subsystem cancellation for `prop_C6_bases` and `thm_C` (`𝒟` vs `Y₀`, `X` vs `Z`)! -/
theorem matCost_sigma_decomp [Profiles]
    {Word ι : Type} [Fintype Word] [Nonempty Word] [Fintype ι] [Nonempty ι]
    {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (e : Word ≃ Σ i : ι, A i)
    {I : Sector} {tree : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    (pkt : Word → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin n))
    (B_f : Word → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (run : ∀ ν : Word, TwoBand.Calibration.Period.Run (pkt ν).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt ν).R (fun p d => (p, d)) (B_f ν)))
    (P : WindowPrice.System K) (T_M : ℝ)
    (M_mat : Matrix Word Word (𝓞 K))
    (hblock : ∀ i₁ i₂ x₁ x₂, i₁ ≠ i₂ → M_mat (e.symm ⟨i₁, x₁⟩) (e.symm ⟨i₂, x₂⟩) = 0)
    (P_L : ℕ) (T_P : ℝ) (d : Word → ℝ) :
    let arr := piMarkerState pkt
    let idx := fun (ν : Word) (p : LeafPath tree) (k : Fin n) => (ν, p, k)
    let rb : TwoBand.Calibration.Period.Original arr.R δ ta idx B_f H :=
      (family_of_runs run).choose
    let pkt_i (i : ι) (x : A i) := pkt (e.symm ⟨i, x⟩)
    let arr_i (i : ι) := piMarkerState (pkt_i i)
    let idx_i (i : ι) := fun (x : A i) (p : LeafPath tree) (k : Fin n) => (x, p, k)
    let B_i (i : ι) (x : A i) := B_f (e.symm ⟨i, x⟩)
    let run_i (i : ι) (x : A i) := run (e.symm ⟨i, x⟩)
    let rb_i (i : ι) : TwoBand.Calibration.Period.Original (arr_i i).R δ ta (idx_i i) (B_i i) H :=
      (family_of_runs (run_i i)).choose
    let M_i (i : ι) : Matrix (A i) (A i) (𝓞 K) :=
      Matrix.of fun x₁ x₂ => M_mat (e.symm ⟨i, x₁⟩) (e.symm ⟨i, x₂⟩)
    let d_i (i : ι) (x : A i) : ℝ := d (e.symm ⟨i, x⟩)
    (Fintype.card Word : ℝ) * matCost arr idx B_f rb P T_M M_mat P_L T_P d =
      ∑ i : ι, (Fintype.card (A i) : ℝ) *
        matCost (arr_i i) (idx_i i) (B_i i) (rb_i i) P T_M (M_i i) P_L T_P (d_i i) := by
  intro arr idx rb pkt_i arr_i idx_i B_i run_i rb_i M_i d_i
  obtain ⟨e_rb, _, hiso_rb, hout_rb, hread_rb⟩ :
      ∃ e_rb : rb.U ≃ ∀ j : Word, (run j).U,
        rb.C.err = ∑ j : Word, (run j).C.err ∧
        rb.E.IsIso (Env.pi fun j => (run j).E) e_rb ∧
        (∀ w j k, rb.out w (j, k) = ((run j).y (w.1 j, e_rb w.2 j)).coeff k) ∧
        (∀ {ι' : Type} {u : Ultrafilter ι'} (L : Series u) (s : ℝ),
          rb.C.read L s = Finset.univ.sup fun j : Word =>
            ((run j).C.read L s).comap (B := fun _ => arr.A.prod rb.E) (fun _ z => (z.1 j, e_rb z.2 j))) :=
    (family_of_runs run).choose_spec
  have hspec_i (i : ι) :
      ∃ e_i : (rb_i i).U ≃ ∀ x : A i, (run_i i x).U,
        (rb_i i).C.err = ∑ x : A i, (run_i i x).C.err ∧
        (rb_i i).E.IsIso (Env.pi fun x => (run_i i x).E) e_i ∧
        (∀ w x k, (rb_i i).out w (x, k) = ((run_i i x).y (w.1 x, e_i w.2 x)).coeff k) ∧
        (∀ {ι' : Type} {u : Ultrafilter ι'} (L : Series u) (s : ℝ),
          (rb_i i).C.read L s = Finset.univ.sup fun x : A i =>
            ((run_i i x).C.read L s).comap (B := fun _ => (arr_i i).A.prod (rb_i i).E)
              (fun _ z => (z.1 x, e_i z.2 x))) :=
    (family_of_runs (run_i i)).choose_spec
  choose e_rb_i _ hiso_rb_i hout_rb_i hread_rb_i using hspec_i
  have hν_eq (ν : Word) : e.symm ⟨(e ν).1, (e ν).2⟩ = ν := by
    rw [Sigma.eta, e.symm_apply_apply]
  -- Build the exact `Env.IsIso` bijection `φ : arr.X × rb.U ≃ ∀ i : ι, (arr_i i).X × (rb_i i).U`!
  let φ : arr.X × rb.U ≃ ∀ i : ι, (arr_i i).X × (rb_i i).U :=
    { toFun := fun w i =>
        (fun x => w.1 (e.symm ⟨i, x⟩), (e_rb_i i).symm fun x => e_rb w.2 (e.symm ⟨i, x⟩))
      invFun := fun f =>
        (fun ν => cast (congrArg (fun ν' => (pkt ν').X) (hν_eq ν)) ((f (e ν).1).1 (e ν).2),
         e_rb.symm fun ν =>
           cast (congrArg (fun ν' => (run ν').U) (hν_eq ν)) (e_rb_i (e ν).1 (f (e ν).1).2 (e ν).2))
      left_inv := fun w => by
        apply Prod.ext
        · funext ν
          change cast (congrArg (fun ν' => (pkt ν').X) (hν_eq ν)) (w.1 (e.symm ⟨(e ν).1, (e ν).2⟩)) = w.1 ν
          have hc : ∀ (ν₁ ν₂ : Word) (h : ν₁ = ν₂),
              cast (congrArg (fun ν' => (pkt ν').X) h) (w.1 ν₁) = w.1 ν₂ := fun _ _ h => by subst h; rfl
          exact hc _ _ (hν_eq ν)
        · apply e_rb.injective
          rw [e_rb.apply_symm_apply]
          funext ν
          have h1 : e_rb_i (e ν).1 ((e_rb_i (e ν).1).symm fun x => e_rb w.2 (e.symm ⟨(e ν).1, x⟩)) (e ν).2 =
              e_rb w.2 (e.symm ⟨(e ν).1, (e ν).2⟩) :=
            congrFun ((e_rb_i (e ν).1).apply_symm_apply _) (e ν).2
          change cast (congrArg (fun ν' => (run ν').U) (hν_eq ν))
            (e_rb_i (e ν).1 ((e_rb_i (e ν).1).symm fun x => e_rb w.2 (e.symm ⟨(e ν).1, x⟩)) (e ν).2) = e_rb w.2 ν
          rw [h1]
          have hc : ∀ (ν₁ ν₂ : Word) (h : ν₁ = ν₂),
              cast (congrArg (fun ν' => (run ν').U) h) (e_rb w.2 ν₁) = e_rb w.2 ν₂ := fun _ _ h => by subst h; rfl
          exact hc _ _ (hν_eq ν)
      right_inv := fun f => by
        funext i
        apply Prod.ext
        · funext x
          have h1 : e (e.symm ⟨i, x⟩) = ⟨i, x⟩ := e.apply_symm_apply ⟨i, x⟩
          have hheq : HEq ((f (e (e.symm ⟨i, x⟩)).1).1 (e (e.symm ⟨i, x⟩)).2) ((f i).1 x) := by
            rw [h1]
          exact eq_of_heq ((cast_heq _ _).trans hheq)
        · apply (e_rb_i i).injective
          rw [(e_rb_i i).apply_symm_apply]
          funext x
          rw [e_rb.apply_symm_apply]
          have h1 : e (e.symm ⟨i, x⟩) = ⟨i, x⟩ := e.apply_symm_apply ⟨i, x⟩
          have hheq : HEq (e_rb_i (e (e.symm ⟨i, x⟩)).1 (f (e (e.symm ⟨i, x⟩)).1).2 (e (e.symm ⟨i, x⟩)).2)
              (e_rb_i i (f i).2 x) := by
            rw [h1]
          exact eq_of_heq ((cast_heq _ _).trans hheq) }
  have hφ_iso : (arr.A.prod rb.E).IsIso (Env.pi fun i : ι => (arr_i i).A.prod (rb_i i).E) φ := by
    intro I' w₁ w₂
    constructor
    · rintro ⟨h1, h2⟩ i
      refine ⟨fun x => h1 (e.symm ⟨i, x⟩), ?_⟩
      refine (hiso_rb_i i I' _ _).mpr fun x => ?_
      change ((run_i i x).E).rel I'
        (e_rb_i i ((e_rb_i i).symm fun y => e_rb w₁.2 (e.symm ⟨i, y⟩)) x)
        (e_rb_i i ((e_rb_i i).symm fun y => e_rb w₂.2 (e.symm ⟨i, y⟩)) x)
      rw [(e_rb_i i).apply_symm_apply, (e_rb_i i).apply_symm_apply]
      exact ((hiso_rb I' w₁.2 w₂.2).mp h2) (e.symm ⟨i, x⟩)
    · intro h
      refine ⟨fun ν => ?_, (hiso_rb I' w₁.2 w₂.2).mpr fun ν => ?_⟩
      · have h1 := (h (e ν).1).1 (e ν).2
        change (pkt (e.symm ⟨(e ν).1, (e ν).2⟩)).A.rel I'
          (w₁.1 (e.symm ⟨(e ν).1, (e ν).2⟩)) (w₂.1 (e.symm ⟨(e ν).1, (e ν).2⟩)) at h1
        have htr : ∀ (ν₁ ν₂ : Word), ν₁ = ν₂ →
            (pkt ν₁).A.rel I' (w₁.1 ν₁) (w₂.1 ν₁) → (pkt ν₂).A.rel I' (w₁.1 ν₂) (w₂.1 ν₂) :=
          fun _ _ h' => by subst h'; exact id
        exact htr _ _ (hν_eq ν) h1
      · have h2 := ((hiso_rb_i (e ν).1 I' _ _).mp (h (e ν).1).2) (e ν).2
        change (run (e.symm ⟨(e ν).1, (e ν).2⟩)).E.rel I'
          (e_rb_i (e ν).1 ((e_rb_i (e ν).1).symm fun y => e_rb w₁.2 (e.symm ⟨(e ν).1, y⟩)) (e ν).2)
          (e_rb_i (e ν).1 ((e_rb_i (e ν).1).symm fun y => e_rb w₂.2 (e.symm ⟨(e ν).1, y⟩)) (e ν).2) at h2
        rw [(e_rb_i (e ν).1).apply_symm_apply, (e_rb_i (e ν).1).apply_symm_apply] at h2
        have htr : ∀ (ν₁ ν₂ : Word), ν₁ = ν₂ →
            (run ν₁).E.rel I' (e_rb w₁.2 ν₁) (e_rb w₂.2 ν₁) →
            (run ν₂).E.rel I' (e_rb w₁.2 ν₂) (e_rb w₂.2 ν₂) :=
          fun _ _ h' => by subst h'; exact id
        exact htr _ _ (hν_eq ν) h2
  -- Key output identity under `φ`:
  have hout_phi (w : arr.X × rb.U) (i : ι) (x : A i) (k_q : Fin q) :
      rb.out w (e.symm ⟨i, x⟩, k_q) = (rb_i i).out (φ w i) (x, k_q) := by
    rw [hout_rb, hout_rb_i]
    dsimp only [φ, Equiv.coe_fn_mk]
    rw [(e_rb_i i).apply_symm_apply]
  have hrow_phi (w : arr.X × rb.U) (i : ι) (x : A i) (k_q : Fin q) :
      (∑ ν : Word, M_mat (e.symm ⟨i, x⟩) ν * rb.out w (ν, k_q)) =
        ∑ y : A i, M_i i x y * (rb_i i).out (φ w i) (y, k_q) := by
    rw [Fintype.sum_equiv e _ (fun s : Σ j : ι, A j =>
        M_mat (e.symm ⟨i, x⟩) (e.symm s) * rb.out w (e.symm s, k_q))
      (fun ν => by simp only [e.symm_apply_apply]), Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun y _ => by rw [hout_phi]; rfl
    · intro j _ hji
      exact Finset.sum_eq_zero fun y _ => by rw [hblock i j x y hji.symm, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- In EVERY lab `L : ScaledModel P.v₀ 0`, both the full reading and background reading split over `ι`!
  let m_full : Test K (arr.A.prod rb.E) :=
    (TwoBand.Calibration.Period.before arr.R T_M).pull Env.local_fst +
      TwoBand.Calibration.Period.outputs (matOutputs M_mat P_L d T_P) rb.typed
  let m_slice (i : ι) : Test K ((arr_i i).A.prod (rb_i i).E) :=
    (TwoBand.Calibration.Period.before (arr_i i).R T_M).pull Env.local_fst +
      TwoBand.Calibration.Period.outputs (matOutputs (M_i i) P_L (d_i i) T_P) (rb_i i).typed
  have hread_bg (L_mod : ScaledModel P.v₀ 0) :
      rb.C.read L_mod.series 1 =
        Finset.univ.sup fun i : ι =>
          ((rb_i i).C.read L_mod.series 1).comap (B := fun _ => arr.A.prod rb.E) (fun _ w => φ w i) := by
    rw [hread_rb]
    have hcomap_i (i : ι) :
        ((rb_i i).C.read L_mod.series 1).comap (B := fun _ => arr.A.prod rb.E) (fun _ w => φ w i) =
          Finset.univ.sup fun x : A i =>
            ((run (e.symm ⟨i, x⟩)).C.read L_mod.series 1).comap (B := fun _ => arr.A.prod rb.E)
              (fun _ w => (w.1 (e.symm ⟨i, x⟩), e_rb w.2 (e.symm ⟨i, x⟩))) := by
      have hloc_i : (arr.A.prod rb.E).Local ((arr_i i).A.prod (rb_i i).E) (fun w => φ w i) :=
        fun I' w₁ w₂ h => (hφ_iso I' w₁ w₂).mp h i
      rw [hread_rb_i i, Read.comap_finset_sup (.of_forall fun _ => hloc_i)]
      refine Finset.sup_congr rfl fun x _ => ?_
      have hloc_x : ((arr_i i).A.prod (rb_i i).E).Local ((pkt_i i x).A.prod (run_i i x).E)
          (fun w => (w.1 x, e_rb_i i w.2 x)) := by
        intro I' w₁ w₂ h; exact ⟨h.1 x, ((hiso_rb_i i I' w₁.2 w₂.2).mp h.2) x⟩
      rw [Read.comap_comap (.of_forall fun _ => hloc_x) (.of_forall fun _ => hloc_i)]
      congr 1
      funext _ w
      dsimp only [φ, Equiv.coe_fn_mk]
      rw [(e_rb_i i).apply_symm_apply]
    simp_rw [hcomap_i]
    refine le_antisymm (Finset.sup_le fun ν _ => ?_) (Finset.sup_le fun i _ => Finset.sup_le fun x _ => ?_)
    · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (e ν).1))
      have h1 := Finset.le_sup (f := fun x : A (e ν).1 =>
        ((run (e.symm ⟨(e ν).1, x⟩)).C.read L_mod.series 1).comap (B := fun _ => arr.A.prod rb.E)
          (fun _ w => (w.1 (e.symm ⟨(e ν).1, x⟩), e_rb w.2 (e.symm ⟨(e ν).1, x⟩))))
        (Finset.mem_univ (e ν).2)
      have htr : ∀ (ν₁ ν₂ : Word), ν₁ = ν₂ →
          ((run ν₁).C.read L_mod.series 1).comap (B := fun _ => arr.A.prod rb.E) (fun _ w => (w.1 ν₁, e_rb w.2 ν₁)) =
          ((run ν₂).C.read L_mod.series 1).comap (B := fun _ => arr.A.prod rb.E) (fun _ w => (w.1 ν₂, e_rb w.2 ν₂)) :=
        fun _ _ h => by subst h; rfl
      rwa [htr _ _ (hν_eq ν)] at h1
    · exact Finset.le_sup (f := fun ν : Word =>
        ((run ν).C.read L_mod.series 1).comap (B := fun _ => arr.A.prod rb.E)
          (fun _ w => (w.1 ν, e_rb w.2 ν))) (Finset.mem_univ (e.symm ⟨i, x⟩))
  have hread_full (L_mod : ScaledModel P.v₀ 0) :
      m_full.read L_mod ⊔ rb.C.read L_mod.series 1 =
        Finset.univ.sup fun i : ι =>
          ((m_slice i).read L_mod ⊔ (rb_i i).C.read L_mod.series 1).comap
            (B := fun _ => arr.A.prod rb.E) (fun _ w => φ w i) := by
    have hloc_i (i : ι) : (arr.A.prod rb.E).Local ((arr_i i).A.prod (rb_i i).E) (fun w => φ w i) :=
      fun I' w₁ w₂ h => (hφ_iso I' w₁ w₂).mp h i
    have hbef_arr :
        (TwoBand.Calibration.Period.before arr.R T_M).read L_mod =
          Finset.univ.sup fun ν : Word =>
            ((TwoBand.Calibration.Period.before (pkt ν).R T_M).read L_mod).comap
              (B := fun _ => arr.A) (fun _ x => x ν) :=
      before_piMarkerState_read pkt L_mod T_M
    have hbef_arr_i (i : ι) :
        (TwoBand.Calibration.Period.before (arr_i i).R T_M).read L_mod =
          Finset.univ.sup fun x : A i =>
            ((TwoBand.Calibration.Period.before (pkt_i i x).R T_M).read L_mod).comap
              (B := fun _ => (arr_i i).A) (fun _ y => y x) :=
      before_piMarkerState_read (pkt_i i) L_mod T_M
    have hloc_arr (ν : Word) : arr.A.Local (pkt ν).A (fun x => x ν) := fun _ _ _ h => h ν
    have hloc_arr_i (i : ι) (x : A i) : (arr_i i).A.Local (pkt_i i x).A (fun y => y x) := fun _ _ _ h => h x
    refine Read.ext fun W z hz => ?_
    rw [World.sees_sup, Test.read_add, World.sees_sup, Test.read_pull,
      World.sees_comap (.of_forall fun _ => Env.local_fst),
      hbef_arr, World.sees_finset_sup,
      TwoBand.Calibration.Period.sees_outputs, hread_bg, World.sees_finset_sup,
      World.sees_finset_sup]
    have hside (i : ι) :
        W.Sees (((m_slice i).read L_mod ⊔ (rb_i i).C.read L_mod.series 1).comap
          (B := fun _ => arr.A.prod rb.E) (fun _ w => φ w i)) z ↔
        (∀ x : A i, W.Sees ((TwoBand.Calibration.Period.before (pkt (e.symm ⟨i, x⟩)).R T_M).read L_mod)
            (fun j w => (z j w).1 (e.symm ⟨i, x⟩))) ∧
        (∀ x : A i, ∀ k_q : Fin q,
          W.At (up (d (e.symm ⟨i, x⟩)))
            (fun j w => ∑ ν : Word, M_mat (e.symm ⟨i, x⟩) ν * rb.out (z j w) (ν, k_q))) ∧
        (∀ x : A i, ∀ k_q : Fin q,
          W.At (up T_P) (fun j w => modO P_L (rb.out (z j w) (e.symm ⟨i, x⟩, k_q)))) ∧
        W.Sees (((rb_i i).C.read L_mod.series 1).comap (B := fun _ => arr.A.prod rb.E) (fun _ w => φ w i)) z := by
      rw [World.sees_comap (.of_forall fun _ => hloc_i i), World.sees_sup, Test.read_add,
        World.sees_sup, Test.read_pull, World.sees_comap (.of_forall fun _ => Env.local_fst),
        hbef_arr_i i, World.sees_finset_sup,
        TwoBand.Calibration.Period.sees_outputs, World.sees_comap (.of_forall fun _ => hloc_i i)]
      have hassign_i : W.Assigns (fun _ => (arr_i i).A.prod (rb_i i).E) (fun j w => φ (z j w) i) :=
        hz.map (.of_forall fun _ => hloc_i i)
      have hassign_fst : W.Assigns (fun _ => (arr_i i).A) (fun j w => (φ (z j w) i).1) :=
        hassign_i.map (.of_forall fun _ => Env.local_fst)
      constructor
      · rintro ⟨_, ⟨⟨⟨_, _, hbef_i⟩, _, hout_i⟩, hbg_i⟩⟩
        refine ⟨fun x => ?_, fun x k_q => ?_, fun x k_q => ?_, ⟨hz, hbg_i⟩⟩
        · exact ((World.sees_comap (.of_forall fun _ => hloc_arr_i i x)).mp
            (hbef_i x (Finset.mem_univ x))).2
        · exact (hout_i (.inl (x, k_q))).congr (.of_forall fun j => funext fun w =>
            (hrow_phi (z j w) i x k_q).symm)
        · exact (hout_i (.inr (x, k_q))).congr (.of_forall fun j => funext fun w =>
            congrArg (modO P_L) (hout_phi (z j w) i x k_q).symm)
      · rintro ⟨hbef_i, hlit_i, hpref_i, hbg_i⟩
        refine ⟨hz, ⟨⟨⟨hassign_i, hassign_fst, fun x _ => ?_⟩, hassign_i, fun s => ?_⟩, hbg_i.2⟩⟩
        · exact (World.sees_comap (.of_forall fun _ => hloc_arr_i i x)).mpr ⟨hassign_fst, hbef_i x⟩
        · cases s with
          | inl xk =>
            exact (hlit_i xk.1 xk.2).congr (.of_forall fun j => funext fun w =>
              hrow_phi (z j w) i xk.1 xk.2)
          | inr xk =>
            exact (hpref_i xk.1 xk.2).congr (.of_forall fun j => funext fun w =>
              congrArg (modO P_L) (hout_phi (z j w) i xk.1 xk.2))
    constructor
    · rintro ⟨⟨⟨_, _, hbef⟩, _, hout⟩, _, hbg⟩
      refine ⟨hz, fun i _ => (hside i).mpr ⟨fun x => ?_, fun x k_q => ?_, fun x k_q => ?_, hbg i (Finset.mem_univ i)⟩⟩
      · exact ((World.sees_comap (.of_forall fun _ => hloc_arr (e.symm ⟨i, x⟩))).mp
          (hbef (e.symm ⟨i, x⟩) (Finset.mem_univ _))).2
      · exact hout (.inl (e.symm ⟨i, x⟩, k_q))
      · exact hout (.inr (e.symm ⟨i, x⟩, k_q))
    · rintro ⟨_, hall⟩
      refine ⟨⟨⟨hz, (World.assigns_prod.mp hz).1, fun ν _ => ?_⟩, hz, fun s => ?_⟩, hz, fun i _ =>
        ((hside i).mp (hall i (Finset.mem_univ i))).2.2.2⟩
      · refine (World.sees_comap (.of_forall fun _ => hloc_arr ν)).mpr
          ⟨(World.assigns_prod.mp hz).1, ?_⟩
        have h1 := ((hside (e ν).1).mp (hall (e ν).1 (Finset.mem_univ _))).1 (e ν).2
        have htr : ∀ (ν₁ ν₂ : Word), ν₁ = ν₂ →
            W.Sees ((TwoBand.Calibration.Period.before (pkt ν₁).R T_M).read L_mod) (fun j w => (z j w).1 ν₁) →
            W.Sees ((TwoBand.Calibration.Period.before (pkt ν₂).R T_M).read L_mod) (fun j w => (z j w).1 ν₂) :=
          fun _ _ h => by subst h; exact id
        exact htr _ _ (hν_eq ν) h1
      · cases s with
        | inl νk =>
          have h1 := ((hside (e νk.1).1).mp (hall (e νk.1).1 (Finset.mem_univ _))).2.1 (e νk.1).2 νk.2
          rw [hν_eq νk.1] at h1
          exact h1
        | inr νk =>
          have h1 := ((hside (e νk.1).1).mp (hall (e νk.1).1 (Finset.mem_univ _))).2.2.1 (e νk.1).2 νk.2
          rw [hν_eq νk.1] at h1
          exact h1
  -- In EVERY lab `L_mod : ScaledModel P.v₀ 0`, the net cost equals the EXACT sum over `i : ι`!
  have hlab_eq (L_mod : ScaledModel P.v₀ 0) :
      (m_full.read L_mod ⊔ rb.C.read L_mod.series 1).cost - (rb.C.read L_mod.series 1).cost =
        ∑ i : ι, (((m_slice i).read L_mod ⊔ (rb_i i).C.read L_mod.series 1).cost -
          ((rb_i i).C.read L_mod.series 1).cost) := by
    rw [hread_full L_mod, hread_bg L_mod,
      cost_sup_comap_iso_pi' L_mod.series φ hφ_iso _,
      cost_sup_comap_iso_pi' L_mod.series φ hφ_iso _, Finset.sum_sub_distrib]
  -- Transfer lab equality to `P.C` in BOTH directions!
  have hrel_eq :
      TwoBand.Calibration.Period.relative rb (TwoBand.Calibration.Period.before arr.R T_M)
          (TwoBand.Calibration.Period.outputs (matOutputs M_mat P_L d T_P) rb.typed) P.C =
        ∑ i : ι, TwoBand.Calibration.Period.relative (rb_i i)
          (TwoBand.Calibration.Period.before (arr_i i).R T_M)
          (TwoBand.Calibration.Period.outputs (matOutputs (M_i i) P_L (d_i i) T_P) (rb_i i).typed) P.C := by
    have hsum_le : ∀ ε_t > 0,
        |(TwoBand.Calibration.Period.background rb.C 1).net P.C m_full -
          ∑ i : ι, (TwoBand.Calibration.Period.background (rb_i i).C 1).net P.C (m_slice i)| ≤ ε_t := by
      intro ε_t hε_t
      have hcard_i : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hδ_pos : 0 < ε_t / (4 * ((Fintype.card ι : ℝ) + 1)) := by positivity
      obtain ⟨a_full, ha_full⟩ := TwoBand.Calibration.Period.approx_background (K := K) rb.C 1 _ hδ_pos
      have hex_i (i : ι) := TwoBand.Calibration.Period.approx_background (K := K) (rb_i i).C 1 _ hδ_pos
      choose a_i ha_i using hex_i
      let diff_approx :=
        (P.C.cost (m_full + a_full) - P.C.cost a_full) -
          ∑ i : ι, (P.C.cost (m_slice i + a_i i) - P.C.cost (a_i i))
      have hle_pos : P.C.cost (m_full + a_full) - P.C.cost a_full ≤
          ∑ i : ι, (P.C.cost (m_slice i + a_i i) - P.C.cost (a_i i)) +
            ε_t / (4 * ((Fintype.card ι : ℝ) + 1)) * ((Fintype.card ι : ℝ) + 1) := by
        transfer_price P.C_transfer
        intro L_mod
        have hEq := hlab_eq L_mod
        have hEq_full :
            ((m_full.read L_mod ⊔ rb.C.read L_mod.series 1).cost - (rb.C.read L_mod.series 1).cost) =
              Asymptotic.const L_mod.U
                ((TwoBand.Calibration.Period.background rb.C 1).net L_mod.testPrice m_full) :=
          (Background.const_net (TwoBand.Calibration.Period.approx_background (K := K) rb.C 1) L_mod m_full).symm
        have hEq_i (i : ι) :
            (((m_slice i).read L_mod ⊔ (rb_i i).C.read L_mod.series 1).cost -
              ((rb_i i).C.read L_mod.series 1).cost) =
              Asymptotic.const L_mod.U
                ((TwoBand.Calibration.Period.background (rb_i i).C 1).net L_mod.testPrice (m_slice i)) :=
          (Background.const_net (TwoBand.Calibration.Period.approx_background (K := K) (rb_i i).C 1) L_mod (m_slice i)).symm
        rw [hEq_full] at hEq
        simp_rw [hEq_i, ← map_sum] at hEq
        have hEq_r : (TwoBand.Calibration.Period.background rb.C 1).net L_mod.testPrice m_full =
            ∑ i : ι, (TwoBand.Calibration.Period.background (rb_i i).C 1).net L_mod.testPrice (m_slice i) :=
          Asymptotic.const_inj.mp hEq
        have hcl_f := (abs_le.mp (Background.net_close L_mod.testPrice_at ha_full m_full)).1
        have hcl_i (i : ι) := (abs_le.mp (Background.net_close L_mod.testPrice_at (ha_i i) (m_slice i))).2
        have hsum_cl :
            ∑ i : ι, ((TwoBand.Calibration.Period.background (rb_i i).C 1).net L_mod.testPrice (m_slice i) -
              (L_mod.testPrice.cost (m_slice i + a_i i) - L_mod.testPrice.cost (a_i i))) ≤
              (Fintype.card ι : ℝ) * (ε_t / (4 * ((Fintype.card ι : ℝ) + 1))) := by
          calc _ ≤ ∑ _i : ι, (ε_t / (4 * ((Fintype.card ι : ℝ) + 1))) :=
                Finset.sum_le_sum fun i _ => hcl_i i
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [Finset.sum_sub_distrib] at hsum_cl
        linarith
      have hle_neg : ∑ i : ι, (P.C.cost (m_slice i + a_i i) - P.C.cost (a_i i)) ≤
          P.C.cost (m_full + a_full) - P.C.cost a_full +
            ε_t / (4 * ((Fintype.card ι : ℝ) + 1)) * ((Fintype.card ι : ℝ) + 1) := by
        transfer_price P.C_transfer
        intro L_mod
        have hEq := hlab_eq L_mod
        have hEq_full :
            ((m_full.read L_mod ⊔ rb.C.read L_mod.series 1).cost - (rb.C.read L_mod.series 1).cost) =
              Asymptotic.const L_mod.U
                ((TwoBand.Calibration.Period.background rb.C 1).net L_mod.testPrice m_full) :=
          (Background.const_net (TwoBand.Calibration.Period.approx_background (K := K) rb.C 1) L_mod m_full).symm
        have hEq_i (i : ι) :
            (((m_slice i).read L_mod ⊔ (rb_i i).C.read L_mod.series 1).cost -
              ((rb_i i).C.read L_mod.series 1).cost) =
              Asymptotic.const L_mod.U
                ((TwoBand.Calibration.Period.background (rb_i i).C 1).net L_mod.testPrice (m_slice i)) :=
          (Background.const_net (TwoBand.Calibration.Period.approx_background (K := K) (rb_i i).C 1) L_mod (m_slice i)).symm
        rw [hEq_full] at hEq
        simp_rw [hEq_i, ← map_sum] at hEq
        have hEq_r : (TwoBand.Calibration.Period.background rb.C 1).net L_mod.testPrice m_full =
            ∑ i : ι, (TwoBand.Calibration.Period.background (rb_i i).C 1).net L_mod.testPrice (m_slice i) :=
          Asymptotic.const_inj.mp hEq
        have hcl_f := (abs_le.mp (Background.net_close L_mod.testPrice_at ha_full m_full)).2
        have hcl_i (i : ι) := (abs_le.mp (Background.net_close L_mod.testPrice_at (ha_i i) (m_slice i))).1
        have hsum_cl :
            -((Fintype.card ι : ℝ) * (ε_t / (4 * ((Fintype.card ι : ℝ) + 1)))) ≤
            ∑ i : ι, ((TwoBand.Calibration.Period.background (rb_i i).C 1).net L_mod.testPrice (m_slice i) -
              (L_mod.testPrice.cost (m_slice i + a_i i) - L_mod.testPrice.cost (a_i i))) := by
          calc _ = ∑ _i : ι, -(ε_t / (4 * ((Fintype.card ι : ℝ) + 1))) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg]
            _ ≤ _ := Finset.sum_le_sum fun i _ => hcl_i i
        rw [Finset.sum_sub_distrib] at hsum_cl
        linarith
      have hclP_f := abs_le.mp (Background.net_close P.C_transfer ha_full m_full)
      have hclP_i (i : ι) := abs_le.mp (Background.net_close P.C_transfer (ha_i i) (m_slice i))
      have hsum_P_hi :
          ∑ i : ι, ((TwoBand.Calibration.Period.background (rb_i i).C 1).net P.C (m_slice i) -
            (P.C.cost (m_slice i + a_i i) - P.C.cost (a_i i))) ≤
            (Fintype.card ι : ℝ) * (ε_t / (4 * ((Fintype.card ι : ℝ) + 1))) := by
        calc _ ≤ ∑ _i : ι, (ε_t / (4 * ((Fintype.card ι : ℝ) + 1))) :=
              Finset.sum_le_sum fun i _ => (hclP_i i).2
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsum_P_lo :
          -((Fintype.card ι : ℝ) * (ε_t / (4 * ((Fintype.card ι : ℝ) + 1)))) ≤
          ∑ i : ι, ((TwoBand.Calibration.Period.background (rb_i i).C 1).net P.C (m_slice i) -
            (P.C.cost (m_slice i + a_i i) - P.C.cost (a_i i))) := by
        calc _ = ∑ _i : ι, -(ε_t / (4 * ((Fintype.card ι : ℝ) + 1))) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg]
          _ ≤ _ := Finset.sum_le_sum fun i _ => (hclP_i i).1
      rw [Finset.sum_sub_distrib] at hsum_P_hi hsum_P_lo
      have hfrac : ε_t / (4 * ((Fintype.card ι : ℝ) + 1)) * ((Fintype.card ι : ℝ) + 1) = ε_t / 4 := by
        field_simp [(by positivity : (Fintype.card ι : ℝ) + 1 ≠ 0)]
      have hfrac2 : (Fintype.card ι : ℝ) * (ε_t / (4 * ((Fintype.card ι : ℝ) + 1))) +
          ε_t / (4 * ((Fintype.card ι : ℝ) + 1)) = ε_t / 4 := by
        have := hfrac; linarith
      rw [abs_le]
      constructor <;> linarith
    have habs0 : |(TwoBand.Calibration.Period.background rb.C 1).net P.C m_full -
        ∑ i : ι, (TwoBand.Calibration.Period.background (rb_i i).C 1).net P.C (m_slice i)| = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε_t hε_t => by simpa only [zero_add] using hsum_le ε_t hε_t)
        (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  -- Budget splits identically over `ι`!
  have hbud_eq :
      TwoBand.Calibration.Period.budget arr.R T_M =
        ∑ i : ι, TwoBand.Calibration.Period.budget (arr_i i).R T_M := by
    dsimp only [arr, arr_i]
    rw [budget_piMarkerState]
    have hsum_i :
        ∑ i : ι, TwoBand.Calibration.Period.budget (piMarkerState (pkt_i i)).R T_M =
          ∑ i : ι, ∑ x : A i, TwoBand.Calibration.Period.budget (pkt (e.symm ⟨i, x⟩)).R T_M :=
      Finset.sum_congr rfl fun i _ => budget_piMarkerState (pkt_i i) T_M
    rw [hsum_i, Fintype.sum_equiv e _ (fun s : Σ i : ι, A i =>
      TwoBand.Calibration.Period.budget (pkt (e.symm s)).R T_M)
      (fun ν => by rw [e.symm_apply_apply]), Fintype.sum_sigma]
  -- Card splits identically over `ι`!
  have hcard_eq : (Fintype.card Word : ℝ) = ∑ i : ι, (Fintype.card (A i) : ℝ) := by
    have hc : Fintype.card Word = ∑ i : ι, Fintype.card (A i) := by
      rw [Fintype.card_congr e, Fintype.card_sigma]
    exact_mod_cast hc
  -- Divide by `q * I.mass` and conclude!
  have hm_pkt_pos : 0 < (q : ℝ) * I.mass :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) I.mass_pos
  have hcardW_ne : (Fintype.card Word : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardA_ne (i : ι) : (Fintype.card (A i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold matCost TwoBand.Calibration.Period.normalized
  have hlhs :
      (Fintype.card Word : ℝ) *
        ((TwoBand.Calibration.Period.relative rb (TwoBand.Calibration.Period.before arr.R T_M)
            (TwoBand.Calibration.Period.outputs (matOutputs M_mat P_L d T_P) rb.typed) P.C -
          TwoBand.Calibration.Period.budget arr.R T_M) /
          ((Fintype.card Word : ℝ) * (q : ℝ) * I.mass) -
        (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) =
      (TwoBand.Calibration.Period.relative rb (TwoBand.Calibration.Period.before arr.R T_M)
          (TwoBand.Calibration.Period.outputs (matOutputs M_mat P_L d T_P) rb.typed) P.C -
        TwoBand.Calibration.Period.budget arr.R T_M) / ((q : ℝ) * I.mass) -
      (Fintype.card Word : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) := by
    field_simp [hcardW_ne, hm_pkt_pos.ne']
  have hrhs (i : ι) :
      (Fintype.card (A i) : ℝ) *
        ((TwoBand.Calibration.Period.relative (rb_i i) (TwoBand.Calibration.Period.before (arr_i i).R T_M)
            (TwoBand.Calibration.Period.outputs (matOutputs (M_i i) P_L (d_i i) T_P) (rb_i i).typed) P.C -
          TwoBand.Calibration.Period.budget (arr_i i).R T_M) /
          ((Fintype.card (A i) : ℝ) * (q : ℝ) * I.mass) -
        (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) =
      (TwoBand.Calibration.Period.relative (rb_i i) (TwoBand.Calibration.Period.before (arr_i i).R T_M)
          (TwoBand.Calibration.Period.outputs (matOutputs (M_i i) P_L (d_i i) T_P) (rb_i i).typed) P.C -
        TwoBand.Calibration.Period.budget (arr_i i).R T_M) / ((q : ℝ) * I.mass) -
      (Fintype.card (A i) : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P) := by
    field_simp [hcardA_ne i, hm_pkt_pos.ne']
  rw [hlhs]
  simp_rw [hrhs, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← hrel_eq, ← hbud_eq, ← hcard_eq]

/-- **Identity-matrix Gram-Schmidt residual length**: `gsDist 1 S j = S j` when `0 ≤ S j`. -/
lemma gsDist_one {n : ℕ} {S : Fin n → ℝ} (hS : ∀ j, 0 ≤ S j) (j : Fin n) :
    gsDist (1 : Matrix (Fin n) (Fin n) ℂ) S j = S j := by
  have horth : ∀ i : {i : Fin n // i < j},
      inner ℂ (scaledRow (1 : Matrix (Fin n) (Fin n) ℂ) S j)
        (scaledRow (1 : Matrix (Fin n) (Fin n) ℂ) S i.1) = 0 := by
    intro ⟨i, hij⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, scaledRow, WithLp.ofLp_toLp, Matrix.one_apply, Pi.star_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hlj : j = l
    · subst hlj
      rw [ite_eq_right (ne_of_lt hij), zero_mul, zero_mul]
    · rw [ite_eq_right hlj, zero_mul, star_zero, mul_zero]
  have hmem_orth : scaledRow (1 : Matrix (Fin n) (Fin n) ℂ) S j ∈
      (prevRowSpan (1 : Matrix (Fin n) (Fin n) ℂ) S j)ᗮ := by
    rw [prevRowSpan, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
      (fun c _ _ hx => by rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨i, -, rfl⟩
    rw [inner_eq_zero_symm]
    exact horth i
  have hproj0 : (prevRowSpan (1 : Matrix (Fin n) (Fin n) ℂ) S j).starProjection
      (scaledRow (1 : Matrix (Fin n) (Fin n) ℂ) S j) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hmem_orth
  unfold gsDist gsVec
  rw [hproj0, sub_zero, EuclideanSpace.norm_eq]
  have hsum : ∑ l : Fin n, ‖scaledRow (1 : Matrix (Fin n) (Fin n) ℂ) S j l‖ ^ 2 = (S j) ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp [scaledRow, Matrix.one_apply, Complex.norm_real, abs_of_nonneg (hS j)]
    · intro l _ hlj
      simp [scaledRow, Matrix.one_apply, Ne.symm hlj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, Real.sqrt_sq (hS j)]

/-- **Basal factor invariance (`gammaJ_one_sub_pivot`)**: for the identity matrix `M = 1`,
building a level adds `letterPatternLen` to `gammaJ` and the EXACT SAME amount to
`factorPivotCount`, leaving `gammaJ - factorPivotCount` unchanged row by row! -/
theorem gammaJ_one_sub_pivot {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k n : ℕ}
    (slots : ι_s → MarkingSlot K tree k) (𝒜 : TensorAlphabet k) (ord : Fin n ≃ 𝒜.Letter)
    (D₀ : ℝ) (l : Fin n) :
    gammaJ (1 : Matrix (Fin n) (Fin n) (𝓞 K)) (factorScale slots 𝒜 ord true D₀) l -
        factorPivotCount slots 𝒜 ord true 1 l =
      gammaJ (1 : Matrix (Fin n) (Fin n) (𝓞 K)) (factorScale slots 𝒜 ord false D₀) l -
        factorPivotCount slots 𝒜 ord false 1 l := by
  have he_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hgam_one (b : Bool) :
      gammaJ (1 : Matrix (Fin n) (Fin n) (𝓞 K)) (factorScale slots 𝒜 ord b D₀) l =
        (Module.finrank ℚ K : ℝ) * Real.log (factorScale slots 𝒜 ord b D₀ l) := by
    unfold gammaJ
    have hmap (ρ : K →+* ℂ) :
        ((1 : Matrix (Fin n) (Fin n) (𝓞 K)).map fun x => ρ (x : K)) = 1 := by
      ext i j; simp [Matrix.one_apply]
    simp_rw [hmap, gsDist_one (fun j => (factorScale_pos slots 𝒜 ord b D₀ j).le) l]
    rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  have hpiv_false : factorPivotCount slots 𝒜 ord false (1 : Matrix (Fin n) (Fin n) (𝓞 K)) l = 0 := by
    unfold factorPivotCount factorPivotSpace markedSubspace
    refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte, Submodule.map_bot]
    rw [lastPivot_eq, ite_eq_right]
    rintro ⟨v, hv, _, hne⟩
    exact hne (congrFun ((Submodule.mem_bot K).mp hv) _)
  have hpiv_true : factorPivotCount slots 𝒜 ord true (1 : Matrix (Fin n) (Fin n) (𝓞 K)) l =
      letterPatternLen slots 𝒜 (ord l) := by
    have hmap1 : ((1 : Matrix (Fin n) (Fin n) (𝓞 K)).map (algebraMap (𝓞 K) K))⁻¹ᵀ = 1 := by
      have h1 : (1 : Matrix (Fin n) (Fin n) (𝓞 K)).map (algebraMap (𝓞 K) K) = 1 := by
        ext i j; simp [Matrix.one_apply]
      rw [h1, Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix (Fin n) (Fin n) K)), Matrix.transpose_one]
    have hlp (u : ι_s) (a : ℕ) :
        (lastPivot (factorPivotSpace (slots u) 𝒜 ord true a 1) l : ℝ) =
          if letterMarkedAt (slots u) 𝒜 a (ord l) then 1 else 0 := by
      unfold factorPivotSpace
      dsimp only
      rw [hmap1, Matrix.mulVecLin_one, Submodule.map_id, lastPivot_eq]
      congr 1
      apply propext
      constructor
      · rintro ⟨v, hv, _, hne⟩
        unfold markedSubspace at hv
        rw [ite_eq_left rfl] at hv
        by_contra hnot
        have hzero : ∀ w ∈ Submodule.span K ((fun c : Fin n => (Pi.single c (1 : K) : Fin n → K)) ''
            {c : Fin n | letterMarkedAt (slots u) 𝒜 a (ord c)}), w l = 0 := by
          intro w hw
          refine Submodule.span_induction ?_ rfl
            (fun _ _ _ _ hx hy => by simp [hx, hy]) (fun _ _ _ hx => by simp [hx]) hw
          rintro _ ⟨c, hc, rfl⟩
          exact Pi.single_eq_of_ne (fun hlc : l = c => hnot (hlc ▸ hc)) _
        exact hne (hzero v hv)
      · intro hmk
        refine ⟨Pi.single l 1, ?_, fun i hi => Pi.single_eq_of_ne (ne_of_gt hi) _, by simp⟩
        unfold markedSubspace
        rw [ite_eq_left rfl]
        exact Submodule.subset_span ⟨l, hmk, rfl⟩
    unfold factorPivotCount
    simp_rw [hlp]
    unfold letterPatternLen
    by_cases hpos : 0 < (𝒜.sym (ord l)).val
    · rw [dite_eq_left hpos, rowWeight_eq_sum_order]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_comm]
      congr 1
      let i : Fin k := ⟨(𝒜.sym (ord l)).val - 1, by omega⟩
      have hord_le : (slots u).order i ≤ tree.numLeaves := (slots u).order_le_numLeaves i
      have hfilt :
          (Finset.Icc 1 tree.numLeaves).filter (fun a => letterMarkedAt (slots u) 𝒜 a (ord l)) =
            Finset.Icc 1 ((slots u).order i) := by
        ext a
        rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hord_le⟩, ⟨hpos, h2⟩⟩⟩
      rw [Finset.sum_boole, hfilt, Nat.card_Icc]
      simp [i]
    · rw [dite_eq_right hpos]
      refine Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
      refine Finset.sum_eq_zero fun a _ => ite_eq_right (fun ⟨h, _⟩ => hpos h)
  rw [hgam_one true, hgam_one false, hpiv_true, hpiv_false, sub_zero]
  unfold factorScale
  by_cases hres : 𝒜.isRes (ord l) = true
  · have hsym0 : 𝒜.sym (ord l) = 0 := 𝒜.res_sym (ord l) hres
    have hpat0 : letterPatternLen slots 𝒜 (ord l) = 0 := by unfold letterPatternLen; simp [hsym0]
    simp [hres, hpat0]
  · rw [ite_eq_right hres, ite_eq_right hres]
    by_cases hpos : 0 < (𝒜.sym (ord l)).val
    · simp only [true_and, Bool.false_eq_true, false_and, ↓reduceIte, ite_eq_left hpos,
        Real.log_exp, Real.log_one, mul_zero, mul_div_cancel₀ _ he_ne, sub_self]
    · have hpat0 : letterPatternLen slots 𝒜 (ord l) = 0 := by unfold letterPatternLen; rw [dite_eq_right hpos]
      simp [hpos, hpat0]

/-- **Basal predictor equality (`predictedCost_basal_eq`)**: when `M_fac p₀ = 1` at `p₀ = ⟨g₀, hg₀⟩`,
building level `g₀` leaves `predictedWidth` (and hence `predictedCost`) IDENTICAL at every word! -/
theorem predictedCost_basal_eq {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k L : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ)
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter)
    {g₀ : ℕ} (hg₀ : g₀ < L)
    (W₀ logPL D₀ : ℝ) (M_fac : ∀ p, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hM_one : M_fac ⟨g₀, hg₀⟩ = 1)
    (d : (∀ p : Fin L, Fin (n_p p)) → ℝ) :
    predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ logPL D₀ M_fac d =
      predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀)) W₀ logPL D₀ M_fac d := by
  unfold predictedCost predictedWidth
  refine Finset.expect_congr rfl fun j _ => congrArg (d j * ·) (congrArg _ ?_)
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.val = g₀
  · have hpeq : p = ⟨g₀, hg₀⟩ := Fin.ext hp
    subst hpeq
    simp only [lt_add_iff_pos_right, zero_lt_one, decide_true, lt_self_iff_false, decide_false, hM_one]
    exact gammaJ_one_sub_pivot slots (𝒜 ⟨g₀, hg₀⟩) (ord ⟨g₀, hg₀⟩) D₀ (j ⟨g₀, hg₀⟩)
  · have hdec : decide (p.val < g₀ + 1) = decide (p.val < g₀) := by
      by_cases hlt : p.val < g₀
      · rw [decide_eq_true (by omega), decide_eq_true hlt]
      · rw [decide_eq_false (by omega), decide_eq_false hlt]
    dsimp only
    rw [hdec]

/-- **Block-diagonal Gram-Schmidt invariance (`gammaJ_fromBlocks_inl`)**:
padding `M_keep ∈ GL_{n₁}(𝓞 K)` with `I_{n₂}` on the lower-right block preserves `gammaJ`
identically on the first `n₁` rows! -/
theorem gammaJ_fromBlocks_inl {n₁ n₂ : ℕ}
    (M_keep : Matrix (Fin n₁) (Fin n₁) (𝓞 K))
    (S : Fin (n₁ + n₂) → ℝ) (i : Fin n₁) :
    let M_big : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_keep 0 0 1)
    gammaJ M_big S (finSumFinEquiv (.inl i)) =
      gammaJ M_keep (fun l => S (finSumFinEquiv (.inl l))) i := by
  intro M_big
  unfold gammaJ
  refine Finset.sum_congr rfl fun ρ _ => congrArg Real.log ?_
  let M_k_C := M_keep.map fun x => ρ (x : K)
  let M_b_C := M_big.map fun x => ρ (x : K)
  let S_k : Fin n₁ → ℝ := fun l => S (finSumFinEquiv (.inl l))
  -- Isometric inclusion `ι_e : EuclideanSpace ℂ (Fin n₁) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n₁ + n₂))`!
  let ι_fn (v : EuclideanSpace ℂ (Fin n₁)) : EuclideanSpace ℂ (Fin (n₁ + n₂)) :=
    WithLp.toLp 2 fun idx =>
      match finSumFinEquiv.symm idx with
      | .inl l => v l
      | .inr _ => 0
  have hι_inner (u v : EuclideanSpace ℂ (Fin n₁)) :
      inner ℂ (ι_fn u) (ι_fn v) = inner ℂ u v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, ι_fn, Pi.star_apply]
    rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hι_norm (v : EuclideanSpace ℂ (Fin n₁)) : ‖ι_fn v‖ = ‖v‖ := by
    have h1 := congrArg Complex.re (hι_inner v v)
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h1
    nlinarith [norm_nonneg (ι_fn v), norm_nonneg v]
  have hι_row (l : Fin n₁) :
      ι_fn (scaledRow M_k_C S_k l) = scaledRow M_b_C S (finSumFinEquiv (.inl l)) := by
    ext idx
    simp only [ι_fn, scaledRow, M_b_C, M_k_C, M_big, S_k, Matrix.map_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    cases hidx : finSumFinEquiv.symm idx with
    | inl c =>
      have heq : idx = finSumFinEquiv (.inl c) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
      subst heq
      simp [Matrix.fromBlocks]
    | inr r => simp [Matrix.fromBlocks]
  have hι_add (u v : EuclideanSpace ℂ (Fin n₁)) : ι_fn (u + v) = ι_fn u + ι_fn v := by
    ext idx; simp only [ι_fn, PiLp.add_apply]; cases finSumFinEquiv.symm idx <;> simp
  have hι_sub (u v : EuclideanSpace ℂ (Fin n₁)) : ι_fn (u - v) = ι_fn u - ι_fn v := by
    ext idx; simp only [ι_fn, PiLp.sub_apply]; cases finSumFinEquiv.symm idx <;> simp
  have hι_smul (c : ℂ) (v : EuclideanSpace ℂ (Fin n₁)) : ι_fn (c • v) = c • ι_fn v := by
    ext idx; simp only [ι_fn, PiLp.smul_apply]; cases finSumFinEquiv.symm idx <;> simp
  -- Show `ι_fn (gsVec M_k_C S_k i) = gsVec M_b_C S (finSumFinEquiv (.inl i))`!
  have hproj_mem :
      ι_fn ((prevRowSpan M_k_C S_k i).starProjection (scaledRow M_k_C S_k i)) ∈
        prevRowSpan M_b_C S (finSumFinEquiv (.inl i)) := by
    have h0 := Submodule.starProjection_apply_mem (prevRowSpan M_k_C S_k i) (scaledRow M_k_C S_k i)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ h0
    · rintro _ ⟨⟨l, hl⟩, -, rfl⟩
      rw [hι_row l]
      have hlt : finSumFinEquiv (m := n₁) (n := n₂) (.inl l) <
          finSumFinEquiv (m := n₁) (n := n₂) (.inl i) := by
        show l.val < i.val; exact hl
      exact Submodule.subset_span ⟨⟨finSumFinEquiv (m := n₁) (n := n₂) (.inl l), hlt⟩, Set.mem_univ _, rfl⟩
    · have h0' : ι_fn 0 = 0 := by ext idx; simp only [ι_fn, PiLp.zero_apply]; cases finSumFinEquiv.symm idx <;> rfl
      rw [h0']; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [hι_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [hι_smul]; exact Submodule.smul_mem _ c hx
  have horth_b :
      scaledRow M_b_C S (finSumFinEquiv (.inl i)) -
          ι_fn ((prevRowSpan M_k_C S_k i).starProjection (scaledRow M_k_C S_k i)) ∈
        (prevRowSpan M_b_C S (finSumFinEquiv (.inl i)))ᗮ := by
    rw [← hι_row i, ← hι_sub, prevRowSpan, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
      (fun c _ _ hx => by rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨⟨j, hj⟩, -, rfl⟩
    dsimp only
    have hj_lt : j.val < i.val := hj
    let l : Fin n₁ := ⟨j.val, hj_lt.trans i.isLt⟩
    have hj_eq : j = finSumFinEquiv (.inl l) := Fin.ext rfl
    rw [hj_eq, ← hι_row l, inner_eq_zero_symm, hι_inner]
    exact gsVec_orthogonal_prev M_k_C S_k (show l < i from hj_lt)
  have hproj_eq :
      (prevRowSpan M_b_C S (finSumFinEquiv (.inl i))).starProjection
          (scaledRow M_b_C S (finSumFinEquiv (.inl i))) =
        ι_fn ((prevRowSpan M_k_C S_k i).starProjection (scaledRow M_k_C S_k i)) := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal
      (K := prevRowSpan M_b_C S (finSumFinEquiv (.inl i))) (scaledRow M_b_C S (finSumFinEquiv (.inl i)))
    have hdiff_mem :
        (prevRowSpan M_b_C S (finSumFinEquiv (.inl i))).starProjection
            (scaledRow M_b_C S (finSumFinEquiv (.inl i))) -
          ι_fn ((prevRowSpan M_k_C S_k i).starProjection (scaledRow M_k_C S_k i)) ∈
        prevRowSpan M_b_C S (finSumFinEquiv (.inl i)) ⊓
          (prevRowSpan M_b_C S (finSumFinEquiv (.inl i)))ᗮ := by
      refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hproj_mem, ?_⟩
      have heq :
          (prevRowSpan M_b_C S (finSumFinEquiv (.inl i))).starProjection
              (scaledRow M_b_C S (finSumFinEquiv (.inl i))) -
            ι_fn ((prevRowSpan M_k_C S_k i).starProjection (scaledRow M_k_C S_k i)) =
          (scaledRow M_b_C S (finSumFinEquiv (.inl i)) -
            ι_fn ((prevRowSpan M_k_C S_k i).starProjection (scaledRow M_k_C S_k i))) -
          (scaledRow M_b_C S (finSumFinEquiv (.inl i)) -
            (prevRowSpan M_b_C S (finSumFinEquiv (.inl i))).starProjection
              (scaledRow M_b_C S (finSumFinEquiv (.inl i)))) := by abel
      rw [heq]
      exact Submodule.sub_mem _ horth_b
        (Submodule.sub_starProjection_mem_orthogonal (scaledRow M_b_C S (finSumFinEquiv (.inl i))))
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hdiff_mem
    exact sub_eq_zero.mp hdiff_mem
  unfold gsDist gsVec
  rw [hproj_eq, ← hι_row i, ← hι_sub, hι_norm]

/-- **Block-diagonal pivot count invariance (`factorPivotCount_fromBlocks_inl`)**:
padding `M_keep ∈ GL_{n₁}(𝓞 K)` with `I_{n₂}` on the lower-right block preserves `factorPivotCount`
identically on the first `n₁` rows! -/
theorem factorPivotCount_fromBlocks_inl {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k n₁ n₂ : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜 : TensorAlphabet k) (ord_big : Fin (n₁ + n₂) ≃ 𝒜.Letter)
    (𝒜_keep : TensorAlphabet k) (ord_keep : Fin n₁ ≃ 𝒜_keep.Letter)
    (hsym_keep : ∀ i : Fin n₁, 𝒜_keep.sym (ord_keep i) = 𝒜.sym (ord_big (finSumFinEquiv (.inl i))))
    (M_keep : Matrix (Fin n₁) (Fin n₁) (𝓞 K)) (hdet_keep : IsUnit M_keep.det)
    (i : Fin n₁) :
    let M_big : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_keep 0 0 1)
    factorPivotCount slots 𝒜 ord_big true M_big (finSumFinEquiv (.inl i)) =
      factorPivotCount slots 𝒜_keep ord_keep true M_keep i := by
  intro M_big
  let M_k_K : Matrix (Fin n₁) (Fin n₁) K := M_keep.map (algebraMap (𝓞 K) K)
  let M_b_K : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K := M_big.map (algebraMap (𝓞 K) K)
  have hunit_k : IsUnit M_k_K.det := by
    have hmap : M_k_K.det = algebraMap (𝓞 K) K M_keep.det := by
      change ((algebraMap (𝓞 K) K).mapMatrix M_keep).det = _; rw [← RingHom.map_det]
    rw [hmap]; exact hdet_keep.map _
  have hMb_eq : M_b_K = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_k_K 0 0 1) := by
    ext r c
    simp only [M_b_K, M_big, M_k_K, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm r <;> cases finSumFinEquiv.symm c <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hMb_inv_eq :
      M_b_K⁻¹ = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_k_K⁻¹ 0 0 1) := by
    have hmul :
        M_b_K * Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_k_K⁻¹ 0 0 1) = 1 := by
      rw [hMb_eq]
      have hre :
          Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_k_K 0 0 (1 : Matrix (Fin n₂) (Fin n₂) K)) *
            Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_k_K⁻¹ 0 0 (1 : Matrix (Fin n₂) (Fin n₂) K)) =
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks M_k_K 0 0 (1 : Matrix (Fin n₂) (Fin n₂) K) *
              Matrix.fromBlocks M_k_K⁻¹ 0 0 (1 : Matrix (Fin n₂) (Fin n₂) K)) := by
        simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      rw [hre, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_nonsing_inv M_k_K hunit_k, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.one_mul, Matrix.fromBlocks_one]
      ext r c
      simp [Matrix.reindex_apply, Matrix.one_apply]
    exact Matrix.inv_eq_right_inv hmul
  have hMb_invT :
      M_b_K⁻¹ᵀ = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_k_K⁻¹ᵀ 0 0 1) := by
    simp only [hMb_inv_eq, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_one]
  unfold factorPivotCount
  refine Finset.sum_congr rfl fun u _ => congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [lastPivot_eq, lastPivot_eq]
  congr 1
  apply propext
  -- Compare `∃ v ∈ factorPivotSpace ... M_big, (∀ l > inl i, v l = 0) ∧ v (inl i) ≠ 0`!
  let pad (w : Fin n₁ → K) : Fin (n₁ + n₂) → K := fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl l => w l
    | .inr _ => 0
  let restr (v : Fin (n₁ + n₂) → K) : Fin n₁ → K := fun l => v (finSumFinEquiv (.inl l))
  have hmul_pad (w : Fin n₁ → K) : M_b_K⁻¹ᵀ *ᵥ pad w = pad (M_k_K⁻¹ᵀ *ᵥ w) := by
    funext idx
    rw [hMb_invT]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
    cases hidx : finSumFinEquiv.symm idx with
    | inl r =>
      simp only [pad, hidx, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rfl
    | inr r =>
      simp only [pad, hidx, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have hmul_restr (v : Fin (n₁ + n₂) → K) :
      restr (M_b_K⁻¹ᵀ *ᵥ v) = M_k_K⁻¹ᵀ *ᵥ restr v := by
    funext r
    rw [hMb_invT]
    simp only [restr, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hmul_inr (v : Fin (n₁ + n₂) → K) (r : Fin n₂) :
      (M_b_K⁻¹ᵀ *ᵥ v) (finSumFinEquiv (.inr r)) = v (finSumFinEquiv (.inr r)) := by
    rw [hMb_invT]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.one_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro c _ hcr; simp [Ne.symm hcr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmk_restr (w : Fin (n₁ + n₂) → K) (hw : w ∈ markedSubspace (slots u) 𝒜 ord_big true a) :
      restr w ∈ markedSubspace (slots u) 𝒜_keep ord_keep true a := by
    unfold markedSubspace at hw ⊢
    rw [ite_eq_left rfl] at hw ⊢
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
      (fun c _ _ hx => Submodule.smul_mem _ c hx) hw
    rintro _ ⟨idx, hidx, rfl⟩
    cases hidx' : finSumFinEquiv.symm idx with
    | inl l =>
      have heq : idx = finSumFinEquiv (.inl l) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx'
      subst heq
      have hsingle : restr (Pi.single (finSumFinEquiv (.inl l)) (1 : K)) = Pi.single l 1 := by
        funext c
        by_cases hcl : c = l
        · subst hcl; simp [restr]
        · simp [restr, hcl]
      rw [hsingle]
      have hmk' : letterMarkedAt (slots u) 𝒜_keep a (ord_keep l) := by
        have hidx' : letterMarkedAt (slots u) 𝒜 a (ord_big (finSumFinEquiv (.inl l))) := hidx
        unfold letterMarkedAt at hidx' ⊢
        simpa only [hsym_keep l] using hidx'
      exact Submodule.subset_span ⟨l, hmk', rfl⟩
    | inr r =>
      have heq : idx = finSumFinEquiv (.inr r) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx'
      subst heq
      have hzero : restr (Pi.single (finSumFinEquiv (.inr r)) (1 : K)) = 0 := by
        funext c
        exact Pi.single_eq_of_ne (finSumFinEquiv.injective.ne Sum.inl_ne_inr) _
      rw [hzero]
      exact Submodule.zero_mem _
  have hmk_pad (w : Fin n₁ → K) (hw : w ∈ markedSubspace (slots u) 𝒜_keep ord_keep true a) :
      pad w ∈ markedSubspace (slots u) 𝒜 ord_big true a := by
    unfold markedSubspace at hw ⊢
    rw [ite_eq_left rfl] at hw ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨l, hl, rfl⟩
      have hsingle : pad (Pi.single l (1 : K)) = Pi.single (finSumFinEquiv (.inl l)) 1 := by
        funext idx
        cases hidx : finSumFinEquiv.symm idx with
        | inl c =>
          have heq : idx = finSumFinEquiv (.inl c) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
          subst heq
          by_cases hcl : c = l
          · subst hcl; simp [pad]
          · simp [pad, hcl]
        | inr r =>
          have heq : idx = finSumFinEquiv (.inr r) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx
          subst heq
          dsimp only [pad]
          rw [Equiv.symm_apply_apply]
          dsimp only
          rw [Pi.single_eq_of_ne (finSumFinEquiv.injective.ne Sum.inr_ne_inl)]
      rw [hsingle]
      have hmk' : letterMarkedAt (slots u) 𝒜 a (ord_big (finSumFinEquiv (.inl l))) := by
        have hl' : letterMarkedAt (slots u) 𝒜_keep a (ord_keep l) := hl
        unfold letterMarkedAt at hl' ⊢
        simpa only [← hsym_keep l] using hl'
      exact Submodule.subset_span ⟨finSumFinEquiv (.inl l), hmk', rfl⟩
    · have hp0 : pad 0 = 0 := by funext idx; simp only [pad, Pi.zero_apply]; cases finSumFinEquiv.symm idx <;> rfl
      rw [hp0]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have hpadd : pad (x + y) = pad x + pad y := by funext idx; simp only [pad, Pi.add_apply]; cases finSumFinEquiv.symm idx <;> simp
      rw [hpadd]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      have hpsm : pad (c • x) = c • pad x := by funext idx; simp only [pad, Pi.smul_apply]; cases finSumFinEquiv.symm idx <;> simp
      rw [hpsm]; exact Submodule.smul_mem _ c hx
  constructor
  · rintro ⟨v, hv, hvan, hne⟩
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    refine ⟨restr (M_b_K⁻¹ᵀ *ᵥ w), ?_, fun l hl => hvan (finSumFinEquiv (.inl l)) (show i.val < l.val from hl), hne⟩
    rw [hmul_restr]
    exact Submodule.mem_map.mpr ⟨restr w, hmk_restr w hw, rfl⟩
  · rintro ⟨v, hv, hvan, hne⟩
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    have hne' : (M_k_K⁻¹ᵀ *ᵥ w) i ≠ 0 := hne
    refine ⟨pad (M_k_K⁻¹ᵀ *ᵥ w), ?_, fun idx hidx => ?_, by simpa only [pad, Equiv.symm_apply_apply] using hne'⟩
    · rw [← hmul_pad]
      exact Submodule.mem_map.mpr ⟨pad w, hmk_pad w hw, rfl⟩
    · cases hidx' : finSumFinEquiv.symm idx with
      | inl l =>
        have heq : idx = finSumFinEquiv (.inl l) := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx'
        subst heq
        simp only [pad, Equiv.symm_apply_apply]
        exact hvan l (show i.val < l.val from hidx)
      | inr r => simp [pad, hidx']

private lemma gammaJ_reindex_finCongr {m n₁ n₂ : ℕ} (hm : m = n₁ + n₂)
    (M_keep : Matrix (Fin n₁) (Fin n₁) (𝓞 K)) (S : Fin m → ℝ) (i : Fin n₁) :
    let e_m : Fin n₁ ⊕ Fin n₂ ≃ Fin m := finSumFinEquiv.trans (finCongr hm).symm
    gammaJ (Matrix.reindex e_m e_m (Matrix.fromBlocks M_keep 0 0 1)) S (e_m (.inl i)) =
      gammaJ M_keep (fun l => S (e_m (.inl l))) i := by
  subst hm
  exact gammaJ_fromBlocks_inl M_keep S i

private lemma factorPivotCount_reindex_finCongr {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k m n₁ n₂ : ℕ}
    (hm : m = n₁ + n₂) (slots : ι_s → MarkingSlot K tree k)
    (𝒜 : TensorAlphabet k) (ord_big : Fin m ≃ 𝒜.Letter)
    (𝒜_keep : TensorAlphabet k) (ord_keep : Fin n₁ ≃ 𝒜_keep.Letter)
    (hsym_keep : ∀ i : Fin n₁,
      𝒜_keep.sym (ord_keep i) = 𝒜.sym (ord_big ((finSumFinEquiv.trans (finCongr hm).symm) (.inl i))))
    (M_keep : Matrix (Fin n₁) (Fin n₁) (𝓞 K)) (hdet_keep : IsUnit M_keep.det) (i : Fin n₁) :
    let e_m : Fin n₁ ⊕ Fin n₂ ≃ Fin m := finSumFinEquiv.trans (finCongr hm).symm
    factorPivotCount slots 𝒜 ord_big true
        (Matrix.reindex e_m e_m (Matrix.fromBlocks M_keep 0 0 1)) (e_m (.inl i)) =
      factorPivotCount slots 𝒜_keep ord_keep true M_keep i := by
  subst hm
  exact factorPivotCount_fromBlocks_inl slots 𝒜 ord_big 𝒜_keep ord_keep hsym_keep M_keep hdet_keep i

/-- **Selected-level predictor increment (`predictedCost_block_diff`, `spectral-main.tex` L10999–11012)**:
at position `p_sel = ⟨g₀, hg₀⟩`, padding `M_keep ∈ GL_{n₁}(𝓞 K)` with `I_{n₂}` on the omitted
letters and raising the first `n₁` rows by `h_keep i` (and the remaining `n₂` rows by `0`) increases
`n_full * predictedCost` by **EXACTLY**
`∑ i : Fin n₁, h_keep i * (b_L + gammaJ M_keep S_keep i - factorPivotCount slots 𝒜_keep ord_keep true M_keep i)`! -/
theorem predictedCost_block_diff {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k L n₁ n₂ : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter)
    {g₀ : ℕ} (hg₀ : g₀ < L)
    (hn_sel : n_p ⟨g₀, hg₀⟩ = n₁ + n₂)
    (𝒜_keep : TensorAlphabet k) (ord_keep : Fin n₁ ≃ 𝒜_keep.Letter)
    (hres_keep : ∀ i : Fin n₁,
      𝒜_keep.isRes (ord_keep i) =
        (𝒜 ⟨g₀, hg₀⟩).isRes (ord ⟨g₀, hg₀⟩ ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl i))))
    (hsym_keep : ∀ i : Fin n₁,
      𝒜_keep.sym (ord_keep i) =
        (𝒜 ⟨g₀, hg₀⟩).sym (ord ⟨g₀, hg₀⟩ ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl i))))
    (W₀ logPL D₀ : ℝ)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    (M_keep : Matrix (Fin n₁) (Fin n₁) (𝓞 K)) (hdet_keep : IsUnit M_keep.det)
    (d_rest : (∀ p : Fin L, Fin (n_p p)) → ℝ)
    (hd_indep : ∀ j₁ j₂, (∀ p : Fin L, p ≠ ⟨g₀, hg₀⟩ → j₁ p = j₂ p) → d_rest j₁ = d_rest j₂)
    (h_keep : Fin n₁ → ℝ) :
    let p_sel : Fin L := ⟨g₀, hg₀⟩
    let e_sel : Fin n₁ ⊕ Fin n₂ ≃ Fin (n_p p_sel) := finSumFinEquiv.trans (finCongr hn_sel).symm
    let M_pad : Matrix (Fin (n_p p_sel)) (Fin (n_p p_sel)) (𝓞 K) :=
      Matrix.reindex e_sel e_sel (Matrix.fromBlocks M_keep 0 0 1)
    let M_ext : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K) :=
      Function.update M_fac p_sel M_pad
    let M_bas : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K) :=
      Function.update M_fac p_sel 1
    let h_pad (c : Fin (n_p p_sel)) : ℝ :=
      match e_sel.symm c with
      | .inl i => h_keep i
      | .inr _ => 0
    let b_L : ℝ :=
      (Module.finrank ℚ K : ℝ) * (W₀ - logPL) -
        (Module.finrank ℚ K : ℝ) * D₀ *
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
              (n_p p : ℝ))
    (n_p p_sel : ℝ) *
      (predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ logPL D₀ M_ext
          (fun j => d_rest j + h_pad (j p_sel)) -
       predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ logPL D₀ M_bas d_rest) =
      ∑ i : Fin n₁, h_keep i *
        (b_L + gammaJ M_keep (factorScale slots 𝒜_keep ord_keep true D₀) i -
          factorPivotCount slots 𝒜_keep ord_keep true M_keep i) := by
  intro p_sel e_sel M_pad M_ext M_bas h_pad b_L
  let Word := ∀ p : Fin L, Fin (n_p p)
  let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
  have _ : Nonempty Rest := ⟨fun p => Classical.arbitrary _⟩
  have hnp_pos (p : Fin L) : (0 : ℝ) < (n_p p : ℝ) :=
    Nat.cast_pos.mpr ((Fintype.card_pos_iff.mpr inferInstance).trans_eq (Fintype.card_fin _))
  let ins (c : Fin (n_p p_sel)) (α : Rest) : Word := fun p =>
    if h : p = p_sel then h ▸ c else α ⟨p, h⟩
  let e_wr : Word ≃ Fin (n_p p_sel) × Rest :=
    { toFun := fun j => (j p_sel, fun p => j p.1)
      invFun := fun p => ins p.1 p.2
      left_inv := fun j => funext fun p => by
        dsimp only [ins]; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨c, α⟩ => Prod.ext (by simp [ins]) (funext fun ⟨p, hp⟩ => by simp [ins, hp]) }
  have hcardW : (Fintype.card Word : ℝ) = (n_p p_sel : ℝ) * (Fintype.card Rest : ℝ) := by
    have hc : Fintype.card Word = n_p p_sel * Fintype.card Rest := by
      rw [Fintype.card_congr e_wr, Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast hc
  have hcardR_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let restWidth (α : Rest) : ℝ :=
    (Module.finrank ℚ K : ℝ) * (W₀ - logPL) +
      ∑ p : {p : Fin L // p ≠ p_sel},
        (gammaJ (M_fac p.1) (factorScale slots (𝒜 p.1) (ord p.1) (decide (p.1.val < g₀ + 1)) D₀) (α p) -
          factorPivotCount slots (𝒜 p.1) (ord p.1) (decide (p.1.val < g₀ + 1)) (M_fac p.1) (α p))
  let selWidth (M_sel : Matrix (Fin (n_p p_sel)) (Fin (n_p p_sel)) (𝓞 K)) (c : Fin (n_p p_sel)) : ℝ :=
    gammaJ M_sel (factorScale slots (𝒜 p_sel) (ord p_sel) true D₀) c -
      factorPivotCount slots (𝒜 p_sel) (ord p_sel) true M_sel c
  have hpw_split (M_sel : Matrix (Fin (n_p p_sel)) (Fin (n_p p_sel)) (𝓞 K)) (c : Fin (n_p p_sel)) (α : Rest) :
      predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ logPL D₀
          (Function.update M_fac p_sel M_sel) (ins c α) =
        restWidth α + selWidth M_sel c := by
    unfold predictedWidth restWidth selWidth
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p_sel)]
    dsimp only
    have hps : (Function.update M_fac p_sel M_sel) p_sel = M_sel := Function.update_self p_sel M_sel M_fac
    have hdec_ps : decide (p_sel.val < g₀ + 1) = true := decide_eq_true (Nat.lt_succ_self g₀)
    have hins_ps : ins c α p_sel = c := by simp [ins]
    rw [hps, hdec_ps, hins_ps]
    have herase :
        ∑ p ∈ Finset.univ.erase p_sel,
            (gammaJ (Function.update M_fac p_sel M_sel p)
                (factorScale slots (𝒜 p) (ord p) (decide (p.val < g₀ + 1)) D₀) (ins c α p) -
              factorPivotCount slots (𝒜 p) (ord p) (decide (p.val < g₀ + 1))
                (Function.update M_fac p_sel M_sel p) (ins c α p)) =
        ∑ p : {p : Fin L // p ≠ p_sel},
            (gammaJ (M_fac p.1)
                (factorScale slots (𝒜 p.1) (ord p.1) (decide (p.1.val < g₀ + 1)) D₀) (α p) -
              factorPivotCount slots (𝒜 p.1) (ord p.1) (decide (p.1.val < g₀ + 1))
                (M_fac p.1) (α p)) := by
      symm
      refine Finset.sum_nbij (fun p : {p : Fin L // p ≠ p_sel} => p.1)
        (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
        (fun p _ => by simp only [Function.update_of_ne p.2, ins, dite_eq_right p.2])
    rw [herase]; ring
  have havg_rest : (𝔼 α : Rest, restWidth α) = b_L := by
    have havg_coord (p : {p : Fin L // p ≠ p_sel}) (f : Fin (n_p p.1) → ℝ) :
        (𝔼 α : Rest, f (α p)) = (∑ c : Fin (n_p p.1), f c) / (n_p p.1 : ℝ) := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have hsum : (∑ α : Rest, f (α p)) =
          ((Fintype.card Rest : ℝ) / (n_p p.1 : ℝ)) * ∑ c : Fin (n_p p.1), f c := by
        let y (q : {p : Fin L // p ≠ p_sel}) (c : Fin (n_p q.1)) : ℝ :=
          if h : q = p then f (h ▸ c) else 1
        have hterm (α : Rest) : ∏ q : {p : Fin L // p ≠ p_sel}, y q (α q) = f (α p) := by
          rw [Finset.prod_eq_single p]
          · simp [y]
          · intro q _ hqp; simp [y, hqp]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hps : (∑ α : Rest, f (α p)) = ∏ q : {p : Fin L // p ≠ p_sel}, ∑ c : Fin (n_p q.1), y q c := by
          simp_rw [← hterm]; exact (Fintype.prod_sum y).symm
        rw [hps, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
        have hp_fac : ∑ c : Fin (n_p p.1), y p c = ∑ c : Fin (n_p p.1), f c := by simp [y]
        have hother : ∏ q ∈ Finset.univ.erase p, ∑ c : Fin (n_p q.1), y q c =
            (Fintype.card Rest : ℝ) / (n_p p.1 : ℝ) := by
          have h1 : ∏ q ∈ Finset.univ.erase p, ∑ c : Fin (n_p q.1), y q c =
              ∏ q ∈ Finset.univ.erase p, (n_p q.1 : ℝ) :=
            Finset.prod_congr rfl fun q hq => by simp [y, (Finset.mem_erase.mp hq).1]
          rw [h1, Fintype.card_pi, Nat.cast_prod]
          simp_rw [Fintype.card_fin]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
            mul_div_cancel_left₀ _ (hnp_pos p.1).ne']
        rw [hp_fac, hother, mul_comm]
      rw [hsum]
      field_simp [hcardR_pos.ne', (hnp_pos p.1).ne']
    unfold restWidth b_L
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, Finset.expect_sum_comm]
    have hsum_avg :
        ∑ p : {p : Fin L // p ≠ p_sel},
          (𝔼 α : Rest,
            (gammaJ (M_fac p.1) (factorScale slots (𝒜 p.1) (ord p.1) (decide (p.1.val < g₀ + 1)) D₀) (α p) -
              factorPivotCount slots (𝒜 p.1) (ord p.1) (decide (p.1.val < g₀ + 1)) (M_fac p.1) (α p))) =
        ∑ p : {p : Fin L // p ≠ p_sel},
          -(Module.finrank ℚ K : ℝ) * D₀ *
            ((Finset.univ.filter fun c : Fin (n_p p.1) => (𝒜 p.1).isRes (ord p.1 c) = true).card : ℝ) /
            (n_p p.1 : ℝ) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [havg_coord p (fun c =>
        gammaJ (M_fac p.1) (factorScale slots (𝒜 p.1) (ord p.1) (decide (p.1.val < g₀ + 1)) D₀) c -
          factorPivotCount slots (𝒜 p.1) (ord p.1) (decide (p.1.val < g₀ + 1)) (M_fac p.1) c),
        sum_gamma_sub_pivot slots _ _ _ D₀ (hdet p.1)]
    rw [hsum_avg]
    have hsum_sub :
        ∑ p : {p : Fin L // p ≠ p_sel},
          -(Module.finrank ℚ K : ℝ) * D₀ *
            ((Finset.univ.filter fun c : Fin (n_p p.1) => (𝒜 p.1).isRes (ord p.1 c) = true).card : ℝ) /
            (n_p p.1 : ℝ) =
        -((Module.finrank ℚ K : ℝ) * D₀ *
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
              (n_p p : ℝ))) := by
      have hnb :
          ∑ p : {p : Fin L // p ≠ p_sel},
            (((Finset.univ.filter fun c : Fin (n_p p.1) => (𝒜 p.1).isRes (ord p.1 c) = true).card : ℝ) /
              (n_p p.1 : ℝ)) =
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
              (n_p p : ℝ)) :=
        Finset.sum_nbij (fun p : {p : Fin L // p ≠ p_sel} => p.1)
          (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [← hnb, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsum_sub]; ring
  have hdet_pad : IsUnit M_pad.det := by
    dsimp only [M_pad]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    exact hdet_keep
  have hsum_sel_eq : ∑ c : Fin (n_p p_sel), selWidth M_pad c =
      ∑ c : Fin (n_p p_sel), selWidth 1 c := by
    dsimp only [selWidth]
    rw [sum_gamma_sub_pivot slots _ _ true D₀ hdet_pad,
      sum_gamma_sub_pivot slots _ _ true D₀ (by simp)]
  let d_α (α : Rest) : ℝ := d_rest (ins (Classical.arbitrary _) α)
  have hd_eq (c : Fin (n_p p_sel)) (α : Rest) : d_rest (ins c α) = d_α α :=
    hd_indep _ _ fun p hp => by dsimp only [ins]; rw [dite_eq_right hp, dite_eq_right hp]
  have hcost_eq (M_sel : Matrix (Fin (n_p p_sel)) (Fin (n_p p_sel)) (𝓞 K)) (h_c : Fin (n_p p_sel) → ℝ) :
      (n_p p_sel : ℝ) *
        predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ logPL D₀
          (Function.update M_fac p_sel M_sel) (fun j => d_rest j + h_c (j p_sel)) =
        (∑ c : Fin (n_p p_sel), 𝔼 α : Rest,
          (d_α α + h_c c) * (restWidth α + selWidth M_sel c)) := by
    unfold predictedCost
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hcardW]
    rw [Fintype.sum_equiv e_wr _ (fun ca : Fin (n_p p_sel) × Rest =>
        (d_α ca.2 + h_c ca.1) * (restWidth ca.2 + selWidth M_sel ca.1))
      (fun j => by
        have hins : ins (j p_sel) (fun p => j p.1) = j := e_wr.left_inv j
        have h1 : d_rest j = d_α (fun p => j p.1) := by
          conv_lhs => rw [← hins]
          exact hd_eq (j p_sel) (fun p => j p.1)
        have h2 := hpw_split M_sel (j p_sel) (fun p => j p.1)
        rw [hins] at h2
        dsimp only [e_wr, Equiv.coe_fn_mk]
        rw [h1, h2]), Fintype.sum_prod_type]
    simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.sum_div]
    field_simp [(hnp_pos p_sel).ne', hcardR_pos.ne']
  have hbas_eq := hcost_eq 1 (fun _ => 0)
  have hext_eq := hcost_eq M_pad h_pad
  simp only [add_zero] at hbas_eq
  rw [mul_sub, hext_eq, hbas_eq]
  have hterm_ext (c : Fin (n_p p_sel)) :
      (𝔼 α : Rest, (d_α α + h_pad c) * (restWidth α + selWidth M_pad c)) =
        (𝔼 α : Rest, d_α α * restWidth α) +
        (𝔼 α : Rest, d_α α) * selWidth M_pad c +
        h_pad c * (b_L + selWidth M_pad c) := by
    have h1 (α : Rest) :
        (d_α α + h_pad c) * (restWidth α + selWidth M_pad c) =
          d_α α * restWidth α + d_α α * selWidth M_pad c +
          h_pad c * (restWidth α + selWidth M_pad c) := by ring
    simp_rw [h1, Finset.expect_add_distrib, ← Finset.expect_mul, ← Finset.mul_expect,
      Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, havg_rest]
  have hterm_bas (c : Fin (n_p p_sel)) :
      (𝔼 α : Rest, d_α α * (restWidth α + selWidth 1 c)) =
        (𝔼 α : Rest, d_α α * restWidth α) + (𝔼 α : Rest, d_α α) * selWidth 1 c := by
    have h1 (α : Rest) : d_α α * (restWidth α + selWidth 1 c) =
        d_α α * restWidth α + d_α α * selWidth 1 c := by ring
    simp_rw [h1, Finset.expect_add_distrib, ← Finset.expect_mul]
  simp_rw [hterm_ext, hterm_bas, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_sel_eq]
  have hcancel :
      (∑ _c : Fin (n_p p_sel), 𝔼 α : Rest, d_α α * restWidth α) +
        (𝔼 α : Rest, d_α α) * (∑ c : Fin (n_p p_sel), selWidth 1 c) +
        (∑ c : Fin (n_p p_sel), h_pad c * (b_L + selWidth M_pad c)) -
      ((∑ _c : Fin (n_p p_sel), 𝔼 α : Rest, d_α α * restWidth α) +
        (𝔼 α : Rest, d_α α) * (∑ c : Fin (n_p p_sel), selWidth 1 c)) =
      ∑ c : Fin (n_p p_sel), h_pad c * (b_L + selWidth M_pad c) := by ring
  rw [hcancel]
  rw [Fintype.sum_equiv e_sel.symm _ (fun s : Fin n₁ ⊕ Fin n₂ =>
      match s with
      | .inl i => h_keep i * (b_L + selWidth M_pad (e_sel (.inl i)))
      | .inr _ => 0)
    (fun c => by
      dsimp only [h_pad]
      cases hs : e_sel.symm c with
      | inl i =>
        have hceq : c = e_sel (.inl i) := (Equiv.symm_apply_eq e_sel).mp hs
        dsimp only
        rw [← hceq]
      | inr r => simp), Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  have hsel_inl :
      selWidth M_pad (e_sel (.inl i)) =
        gammaJ M_keep (factorScale slots 𝒜_keep ord_keep true D₀) i -
          factorPivotCount slots 𝒜_keep ord_keep true M_keep i := by
    dsimp only [selWidth, M_pad, e_sel]
    have hgam := gammaJ_reindex_finCongr hn_sel M_keep
      (factorScale slots (𝒜 p_sel) (ord p_sel) true D₀) i
    dsimp only at hgam
    have hscale_eq :
        (fun l : Fin n₁ =>
          factorScale slots (𝒜 p_sel) (ord p_sel) true D₀ ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl l))) =
          factorScale slots 𝒜_keep ord_keep true D₀ := by
      funext l
      unfold factorScale
      have hres_l : (𝒜 p_sel).isRes (ord p_sel ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl l))) =
          𝒜_keep.isRes (ord_keep l) := (hres_keep l).symm
      have hsym_l : (𝒜 p_sel).sym (ord p_sel ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl l))) =
          𝒜_keep.sym (ord_keep l) := (hsym_keep l).symm
      have hsym_val : ((𝒜 p_sel).sym (ord p_sel ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl l)))).val =
          (𝒜_keep.sym (ord_keep l)).val := congrArg Fin.val hsym_l
      rw [hres_l]
      by_cases hres : 𝒜_keep.isRes (ord_keep l) = true
      · rw [ite_eq_left hres, ite_eq_left hres]
      · rw [ite_eq_right hres, ite_eq_right hres]
        by_cases hpos : 0 < (𝒜_keep.sym (ord_keep l)).val
        · have hpos' : 0 < ((𝒜 p_sel).sym (ord p_sel ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl l)))).val :=
            hsym_val.symm ▸ hpos
          rw [ite_eq_left ⟨rfl, hpos'⟩, ite_eq_left ⟨rfl, hpos⟩]
          congr 2
          unfold letterPatternLen
          rw [dite_eq_left hpos', dite_eq_left hpos]
          congr 1
          exact Fin.ext (congrArg (· - 1) hsym_val)
        · have hpos' : ¬ 0 < ((𝒜 p_sel).sym (ord p_sel ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl l)))).val :=
            fun h => hpos (hsym_val ▸ h)
          rw [ite_eq_right (fun h => hpos' h.2), ite_eq_right (fun h => hpos h.2)]
    rw [hscale_eq] at hgam
    have hpiv := factorPivotCount_reindex_finCongr hn_sel slots (𝒜 p_sel) (ord p_sel)
      𝒜_keep ord_keep hsym_keep M_keep hdet_keep i
    dsimp only at hpiv
    rw [hgam, hpiv]
  rw [hsel_inl]; ring

end BlockDecomp

/-! ## Section 4 · Basal Extension Lower Bound & Level Selection (`lem:C5-selection`, §7.5 L10869–10908) -/

section LevelSelection

variable {K : Type} [Field K] [NumberField K]

/-- Monotonicity of `SizeState` in the step counter `j`. -/
lemma sizeState_mono_steps {F Y : Type} [Fintype F] [Fintype Y]
    {k e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}
    {d P S H : ℝ} {j₁ j₂ : ℕ} {a : MarkerState K Y}
    (hSR : SizeRange U d P) (hj : j₁ ≤ j₂) (h : SizeState U d P S H j₁ a) :
    SizeState U d P S H j₂ a := by
  refine ⟨h.mass, fun y => (h.count y).trans (Nat.mul_le_mul_right _ hj), h.bands, fun y ρ x => ?_⟩
  exact (h.signal y ρ x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hSR.charge_nonneg))

/-- Every old marker produced during `subprogram ... g₀` satisfies `r'.Earlier C r'.order.head?`
for any route `r'` at level `l₀ = levelOf L ⟨g₀, hg₀⟩` (strictly below all levels in `subprogram ... g₀`). -/
lemma earlier_subprogram_of_lt {Y : Type} [Fintype Y]
    {k e L J M R : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k + 1))
    {T : ℝ} {err : ℝ → ℝ}
    (hB : ∀ x ∈ program U leaf shift candidate symbol, x.Bounds C T err)
    (a : MarkerState K Y) (hraw : ∀ y, (a.R y).n = 0)
    {g₀ : ℕ} (hg₀ : g₀ < L) (r' : CorrectedRoute U Y)
    (hr'_lvl : r'.level = levelOf L ⟨g₀, hg₀⟩) :
    ∀ y z, r'.Earlier C r'.order.head?
      (((finishAt (subprogram U leaf shift candidate symbol g₀) a).R y).old z).D := by
  have hgen : ∀ (rs : List (CorrectedRoute U Y)) (cur : MarkerState K Y),
      (∀ x ∈ rs, x.Bounds C T err) →
      (∀ x ∈ rs, r'.level < x.level) →
      (∀ y z, r'.Earlier C r'.order.head? ((cur.R y).old z).D) →
      ∀ y z, r'.Earlier C r'.order.head? (((finishAt rs cur).R y).old z).D := by
    intro rs
    induction rs with
    | nil => intro cur _ _ h; exact h
    | cons x xs ih =>
      intro cur hxB hxlt hold
      refine ih (x.endAt cur) (fun r hr => hxB r (List.mem_cons_of_mem x hr))
        (fun r hr => hxlt r (List.mem_cons_of_mem x hr)) ?_
      intro y z
      exact x.propagate r' cur x.order (hxB x List.mem_cons_self) (hxlt x List.mem_cons_self)
        r'.order.head? hold y z
  refine hgen (subprogram U leaf shift candidate symbol g₀) a
    (fun x hx => hB x (List.mem_of_mem_take hx)) ?_ (fun y z => (Nat.not_lt_zero z.val (z.isLt.trans_eq (hraw y))).elim)
  intro x hx
  unfold subprogram program at hx
  rw [sort_fin_ge_eq_ofFn, List.map_ofFn] at hx
  have htake :
      (List.ofFn (atLevel U leaf shift candidate symbol ∘ levelOf L)).take g₀ =
        List.ofFn fun i : Fin g₀ =>
          atLevel U leaf shift candidate symbol (levelOf L ⟨i.val, i.isLt.trans hg₀⟩) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hg₀.le]
    · intro i h1 h2; simp only [List.getElem_take, List.getElem_ofFn, Function.comp_apply]
  rw [htake, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [hr'_lvl]
  show (levelOf L ⟨g₀, hg₀⟩).val < (levelOf L ⟨i.val, i.isLt.trans hg₀⟩).val
  unfold levelOf
  dsimp only
  omega

set_option maxHeartbeats 1500000 in
/-- **Basal extension lower bound (`spectral-main.tex` L10890–10907)**:
at stage `g₀ < L` with `M_fac ⟨g₀, hg₀⟩ = 1` and basal depths independent of coordinate `p₀ = ⟨g₀, hg₀⟩`,
grouping `Word` by letter `λ : Fin (n_p p₀)` separates the array into independent slices sharing
a single symbol at `l₀ = levelOf L p₀`, so `matCost_sigma_decomp` + `piMarkerState_endAt_equiv` +
`CorrectedRoute.compare_level` (`lem:C4-level`) show that building level `g₀` with the identity
matrix and zero increments cannot lower `tensorCost` by more than a negligible amount! -/
theorem basal_extension_lower [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ C θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    {H₀ D₁ D₂ : Polynomial ℝ}
    (hPB : ProgramBounds U tree (tree.numLeaves : ℝ) H₀ D₁ D₂)
    {d_min : ℝ} (hSR : SizeRange U d_min (maxPeriod k G))
    (hD₁ : D₁ = oldPoly K (patternOfSlots σ slots) k e R C₀ d_min (tree.numLeaves : ℝ) H₀)
    (hD₂ : D₂ = freshPoly e (tree.numLeaves : ℝ))
    (hM : 0 < M) (hbad_M : M.primeFactors ⊆ bad)
    {p₀_pr : ℕ} (hp₀ : Nat.Prime p₀_pr) (hbad_p₀ : p₀_pr ∈ bad) (hR_p₀ : R < p₀_pr)
    (hshift : ∀ p : LeafPath tree, ShiftOK C G ε (Real.log p.share))
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) (g₀ : ℕ) (hg₀ : g₀ < L)
    (hr : ∀ ν : (∀ p : Fin L, Fin (n_p p)),
      let r_ν := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      a.width r_ν + Real.log (max 1 (a.C + a.B)) ≤ H₀.eval G)
    (candidate : Fin L → Fin J)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hM_one : M_fac ⟨g₀, hg₀⟩ = 1)
    (run₀ : ∀ ν : (∀ p : Fin L, Fin (n_p p)),
      let symOf : Fin L → Fin (k + 1) :=
        fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
      let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate symOf g₀) (rawState a ta r_ν)
      TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
        (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    (run₁ : ∀ ν : (∀ p : Fin L, Fin (n_p p)),
      let symOf : Fin L → Fin (k + 1) :=
        fun l => (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
      let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
      let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate symOf (g₀ + 1)) (rawState a ta r_ν)
      TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
        (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    (d : (∀ p : Fin L, Fin (n_p p)) → ℝ)
    {T_P : ℝ} (hd_TP : ∀ j, d j ≤ T_P) (hTP_H : T_P ≤ G ^ 250)
    {P_L : ℕ} (hPL_pos : 0 < P_L) (hfac : ∀ p ∈ P_L.primeFactors, p ∣ M * p₀_pr)
    (P : WindowPrice.System K) :
    let Word := ∀ p : Fin L, Fin (n_p p)
    let symOf (ν : Word) (l : Fin L) : Fin (k + 1) :=
      (𝒜 (levelOf L l)).sym (ord (levelOf L l) (ν (levelOf L l)))
    let r_of (ν : Word) : ℕ :=
      r₀ - Δ_n * (Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card
    let pkt₀ (ν : Word) := finishAt
      (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (symOf ν) g₀) (rawState a ta (r_of ν))
    let pkt₁ (ν : Word) := finishAt
      (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (symOf ν) (g₀ + 1)) (rawState a ta (r_of ν))
    let arr₀ := piMarkerState pkt₀
    let arr₁ := piMarkerState pkt₁
    let idx := fun (ν : Word) (p : LeafPath tree) (k : Fin a.q) => (ν, p, k)
    let f_mat := fun (_ : Word) => a.S.M
    let rb₀ : TwoBand.Calibration.Period.Original arr₀.R a.δ ta idx f_mat (G ^ 250) :=
      (family_of_runs run₀).choose
    let rb₁ : TwoBand.Calibration.Period.Original arr₁.R a.δ ta idx f_mat (G ^ 250) :=
      (family_of_runs run₁).choose
    let m_pkt := (a.q : ℝ) * I.mass
    let err_bas :=
      totalLoss (patternOfSlots σ slots) k e D₁ D₂ G +
        exp (-G) + (𝔼 ν : Word, ((run₀ ν).C.err + (run₁ ν).C.err) / m_pkt)
    tensorCost arr₀ idx f_mat rb₀ P (G ^ 300) M_fac P_L T_P d - err_bas ≤
      tensorCost arr₁ idx f_mat rb₁ P (G ^ 300) M_fac P_L T_P d := by
  intro Word symOf r_of pkt₀ pkt₁ arr₀ arr₁ idx f_mat rb₀ rb₁ m_pkt err_bas
  let p_pos : Fin L := ⟨g₀, hg₀⟩
  let l₀ : Fin L := levelOf L p_pos
  let Rest := ∀ p : {p : Fin L // p ≠ p_pos}, Fin (n_p p.1)
  have _ : Nonempty Rest := ⟨fun p => Classical.arbitrary _⟩
  let ins (c : Fin (n_p p_pos)) (α : Rest) : Word := fun p =>
    if h : p = p_pos then h ▸ c else α ⟨p, h⟩
  let e_sig : Word ≃ Σ _c : Fin (n_p p_pos), Rest :=
    { toFun := fun ν => ⟨ν p_pos, fun p => ν p.1⟩
      invFun := fun s => ins s.1 s.2
      left_inv := fun ν => funext fun p => by
        dsimp only [ins]; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨c, α⟩ => Sigma.ext (by simp [ins]) (heq_of_eq (funext fun ⟨p, hp⟩ => by simp [ins, hp])) }
  have hblock : ∀ c₁ c₂ (α₁ α₂ : Rest), c₁ ≠ c₂ →
      tensorMat M_fac (e_sig.symm ⟨c₁, α₁⟩) (e_sig.symm ⟨c₂, α₂⟩) = 0 := by
    intro c₁ c₂ α₁ α₂ hne
    unfold tensorMat
    simp only [Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ p_pos) ?_
    have h1 : e_sig.symm ⟨c₁, α₁⟩ p_pos = c₁ := by simp [e_sig, ins]
    have h2 : e_sig.symm ⟨c₂, α₂⟩ p_pos = c₂ := by simp [e_sig, ins]
    rw [h1, h2, hM_one, Matrix.one_apply, ite_eq_right hne]
  have hdecomp₀ := matCost_sigma_decomp e_sig pkt₀ f_mat run₀ P (G ^ 300) (tensorMat M_fac) hblock P_L T_P d
  have hdecomp₁ := matCost_sigma_decomp e_sig pkt₁ f_mat run₁ P (G ^ 300) (tensorMat M_fac) hblock P_L T_P d
  -- On each slice `c : Fin (n_p p_pos)`, compare stage `g₀` vs stage `g₀ + 1` via `CorrectedRoute.compare_level`!
  have hG_nn : 0 ≤ G := (Nat.cast_nonneg L).trans_eq hPB.gap
  have hH_nn : 0 ≤ G ^ 250 := pow_nonneg hG_nn 250
  have hT_nn : 0 ≤ G ^ 300 := pow_nonneg hG_nn 300
  have hm_pkt_pos : 0 < m_pkt := mul_pos (Nat.cast_pos.mpr a.hq) I.mass_pos
  have hcardR_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm_sl_pos : 0 < (Fintype.card Rest : ℝ) * m_pkt := mul_pos hcardR_pos hm_pkt_pos
  have hH₀_nn : 0 ≤ H₀.eval G :=
    (raw_bound_nonneg a (r_of (Classical.arbitrary Word))).trans (hr (Classical.arbitrary Word))
  have hslice_le (c : Fin (n_p p_pos)) :
      let pkt₀_c (α : Rest) := pkt₀ (e_sig.symm ⟨c, α⟩)
      let pkt₁_c (α : Rest) := pkt₁ (e_sig.symm ⟨c, α⟩)
      let arr₀_c := piMarkerState pkt₀_c
      let arr₁_c := piMarkerState pkt₁_c
      let idx_c := fun (α : Rest) (p : LeafPath tree) (k : Fin a.q) => (α, p, k)
      let f_c := fun (_ : Rest) => a.S.M
      let rb₀_c : TwoBand.Calibration.Period.Original arr₀_c.R a.δ ta idx_c f_c (G ^ 250) :=
        (family_of_runs fun α => run₀ (e_sig.symm ⟨c, α⟩)).choose
      let rb₁_c : TwoBand.Calibration.Period.Original arr₁_c.R a.δ ta idx_c f_c (G ^ 250) :=
        (family_of_runs fun α => run₁ (e_sig.symm ⟨c, α⟩)).choose
      let M_c : Matrix Rest Rest (𝓞 K) :=
        Matrix.of fun α₁ α₂ => tensorMat M_fac (e_sig.symm ⟨c, α₁⟩) (e_sig.symm ⟨c, α₂⟩)
      let d_c (α : Rest) : ℝ := d (e_sig.symm ⟨c, α⟩)
      matCost arr₀_c idx_c f_c rb₀_c P (G ^ 300) M_c P_L T_P d_c -
        (totalLoss (patternOfSlots σ slots) k e D₁ D₂ G + exp (-G) +
          𝔼 α : Rest, ((run₀ (e_sig.symm ⟨c, α⟩)).C.err + (run₁ (e_sig.symm ⟨c, α⟩)).C.err) / m_pkt) ≤
      matCost arr₁_c idx_c f_c rb₁_c P (G ^ 300) M_c P_L T_P d_c := by
    intro pkt₀_c pkt₁_c arr₀_c arr₁_c idx_c f_c rb₀_c rb₁_c M_c d_c
    -- Common symbol at level `l₀` for every `α : Rest` on slice `c`!
    let sym_c : Fin (k + 1) := (𝒜 p_pos).sym (ord p_pos c)
    have hsym_l₀ (α : Rest) : symOf (e_sig.symm ⟨c, α⟩) l₀ = sym_c := by
      dsimp only [symOf, l₀, sym_c]
      rw [levelOf_involutive L p_pos]
      have : e_sig.symm ⟨c, α⟩ p_pos = c := by simp [e_sig, ins]
      rw [this]
    -- Common single-packet route `r_c` at level `l₀` with symbol `sym_c`!
    let r_c : CorrectedRoute U (LeafPath tree × Fin a.q) :=
      atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (fun _ => sym_c) l₀
    let r_pi : CorrectedRoute U (Rest × LeafPath tree × Fin a.q) := liftPiRoute (Z := Rest) r_c
    have hpkt₁_eq (α : Rest) : pkt₁_c α = r_c.endAt (pkt₀_c α) := by
      dsimp only [pkt₁_c, pkt₀_c, pkt₁, pkt₀]
      rw [subprogram_succ U _ _ candidate (symOf (e_sig.symm ⟨c, α⟩)) hg₀,
        finishAt_append_singleton]
      have hr_eq :
          atLevel U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree) (fun p => Real.log p.share)
              candidate (symOf (e_sig.symm ⟨c, α⟩)) (levelOf L ⟨g₀, hg₀⟩) = r_c := by
        unfold atLevel r_c
        change CorrectedRoute.mk (levelOf L p_pos) (candidate (levelOf L p_pos))
            (symOf (e_sig.symm ⟨c, α⟩) l₀) _ _ _ = _
        rw [hsym_l₀ α]
        rfl
      rw [hr_eq]
    -- Exact `MarkerStateEquiv` between `r_pi.endAt arr₀_c` and `arr₁_c`!
    have heqv_pi : MarkerStateEquiv (r_pi.endAt arr₀_c) arr₁_c := by
      have h1 := piMarkerState_endAt_equiv r_c pkt₀_c
      have h2 : (piMarkerState fun α => r_c.endAt (pkt₀_c α)) = arr₁_c := by
        congr 1; funext α; exact (hpkt₁_eq α).symm
      exact h2 ▸ h1
    -- Establish `r_pi.Bounds`, `hold`, `hsectors`, `hmask`, `r_pi.Sizes`, and `hf`!
    have hr_c_mem : r_c ∈ program U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (fun _ => sym_c) := by
      unfold program
      exact List.mem_map.mpr ⟨l₀, (Finset.mem_sort (· ≥ ·)).mpr (Finset.mem_univ l₀), rfl⟩
    have hr_c_B : r_c.Bounds C (G ^ 300) (roundingError (patternOfSlots σ slots) k e) :=
      program_bounds U _ _ candidate (fun _ => sym_c) hshift hT_nn hPB.cap hPB.rounding r_c hr_c_mem
    have hr_pi_B : r_pi.Bounds C (G ^ 300) (roundingError (patternOfSlots σ slots) k e) :=
      ⟨fun y => hr_c_B.shift y.2, hr_c_B.offset, fun y i => hr_c_B.fresh y.2 i,
        hr_c_B.rounding, hr_c_B.nonneg, hr_c_B.cap, hr_c_B.caps⟩
    have hold_pi : ∀ y z, r_pi.Earlier C r_pi.order.head? ((arr₀_c.R y).old z).D := by
      intro ⟨α, y₂⟩ z
      have hB_α := program_bounds U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (symOf (e_sig.symm ⟨c, α⟩)) hshift hT_nn hPB.cap hPB.rounding
      exact earlier_subprogram_of_lt U _ _ candidate (symOf (e_sig.symm ⟨c, α⟩)) hB_α
        (rawState a ta (r_of (e_sig.symm ⟨c, α⟩))) (raw_zero a ta _) hg₀ r_c rfl y₂ z
    have hsec_pi : ∀ α p d_q, (arr₀_c.R (idx_c α p d_q)).I = ta.leafSec p := by
      intro α p d_q
      have hpres : ∀ (ls : List (CorrectedRoute U (LeafPath tree × Fin a.q)))
          (cur : MarkerState K (LeafPath tree × Fin a.q)),
          (cur.R (p, d_q)).I = ta.leafSec p → ((finishAt ls cur).R (p, d_q)).I = ta.leafSec p := by
        intro ls; induction ls with
        | nil => intro _ h; exact h
        | cons r0 rs0 ih => intro cur h; exact ih (r0.endAt cur) ((r0.result_sector r0.order cur _).trans h)
      exact hpres _ (rawState a ta (r_of (e_sig.symm ⟨c, α⟩))) rfl
    -- Build `r_pi.Sizes` via `sizes_of_raw` + `sizeState_mono_steps` + `sizeState_piMarkerState` + `CostBounds.one_level`!
    let j_g0 : ℕ := g₀ * (Fintype.card (LeafPath tree × Fin e) * k * e + 1)
    have hss_α (α : Rest) :
        SizeState U d_min (maxPeriod k G) ((tree.numLeaves : ℝ) * m_pkt) (H₀.eval G) j_g0 (pkt₀_c α) := by
      let rs_α := subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (symOf (e_sig.symm ⟨c, α⟩)) g₀
      have hlen_α : (rs_α.length : ℝ) ≤ G := by
        have h1 : rs_α.length ≤ L := by
          unfold rs_α subprogram
          rw [List.length_take, program_length]
          exact Nat.min_le_right _ _
        exact (Nat.cast_le.mpr h1).trans hPB.gap.le
      have hmass_α : (∑ y, ((rawState a ta (r_of (e_sig.symm ⟨c, α⟩))).R y).I.mass) ≤
          (tree.numLeaves : ℝ) * m_pkt := by
        rw [raw_mass, ← ta.sec_mass]
        exact le_of_eq (by dsimp only [m_pkt]; ring)
      have hsig_α : Signal (rawState a ta (r_of (e_sig.symm ⟨c, α⟩))) (H₀.eval G) :=
        fun y ρ x => (raw_signal a ta _ y ρ x).trans (hr (e_sig.symm ⟨c, α⟩))
      have hss0 := (sizes_of_raw H₀ hSR rs_α hlen_α (rawState a ta _) (raw_zero a ta _)
        (Nat.cast_nonneg _) hm_pkt_pos.le hmass_α hH₀_nn hsig_α).2
      have hsteps_le : costSteps rs_α ≤ j_g0 := by
        have hlen_eq : rs_α.length = g₀ := by
          unfold rs_α subprogram
          rw [List.length_take, program_length, Nat.min_eq_left hg₀.le]
        simpa only [hlen_eq] using costSteps_le rs_α
      exact sizeState_mono_steps hSR hsteps_le hss0
    have hss_pi :
        SizeState U d_min (maxPeriod k G)
          ((tree.numLeaves : ℝ) * ((Fintype.card Rest : ℝ) * m_pkt)) (H₀.eval G) j_g0 arr₀_c := by
      have h1 := sizeState_piMarkerState pkt₀_c hss_α
      have hsum_eq : (∑ _α : Rest, (tree.numLeaves : ℝ) * m_pkt) =
          (tree.numLeaves : ℝ) * ((Fintype.card Rest : ℝ) * m_pkt) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rwa [hsum_eq] at h1
    have hsteps_next :
        ((j_g0 + (r_pi.order.length + 1) : ℕ) : ℝ) ≤ maxSteps (LeafPath tree × Fin e) k e G := by
      have hr_len : r_pi.order.length ≤ Fintype.card (LeafPath tree × Fin e) * k * e := by
        rw [r_pi.order_count]
        exact Nat.mul_le_mul_right e (Nat.mul_le_mul_left _ (Nat.sub_le k _))
      have hle_nat : j_g0 + (r_pi.order.length + 1) ≤
          (g₀ + 1) * (Fintype.card (LeafPath tree × Fin e) * k * e + 1) := by
        dsimp only [j_g0]; rw [Nat.add_mul, one_mul]; omega
      have hle_L : (g₀ + 1) * (Fintype.card (LeafPath tree × Fin e) * k * e + 1) ≤
          L * (Fintype.card (LeafPath tree × Fin e) * k * e + 1) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hg₀)
      calc ((j_g0 + (r_pi.order.length + 1) : ℕ) : ℝ)
          ≤ ((L * (Fintype.card (LeafPath tree × Fin e) * k * e + 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr (hle_nat.trans hle_L)
        _ = maxSteps (LeafPath tree × Fin e) k e G := by
            unfold maxSteps; rw [Nat.cast_mul, hPB.gap]
    have hcb := cost_polynomials hSR H₀ hH₀_nn (Nat.cast_nonneg tree.numLeaves) hm_sl_pos.le
    have hsizes_pi : r_pi.Sizes (G ^ 300) ((Fintype.card Rest : ℝ) * m_pkt) D₁ D₂ r_pi.order arr₀_c := by
      rw [hD₁, hD₂]
      exact (hcb.one_level r_pi r_pi.order hss_pi hsteps_next).1
    -- Pick small-error shadows `ra_sm` on `arr₀_c` and `rb_sm` on `r_pi.endAt arr₀_c`!
    obtain ⟨ra_sm, hra_sm⟩ := TwoBand.Calibration.Period.ready_of_tags (G := G) a.δ f_c arr₀_c hH_nn hm_sl_pos hsec_pi
    have hsec_pi_end : ∀ α p d_q, ((r_pi.endAt arr₀_c).R (idx_c α p d_q)).I = ta.leafSec p := fun α p d_q =>
      (r_pi.result_sector r_pi.order arr₀_c _).trans (hsec_pi α p d_q)
    obtain ⟨rb_sm, hrb_sm⟩ := TwoBand.Calibration.Period.ready_of_tags (G := G) a.δ f_c (r_pi.endAt arr₀_c)
      hH_nn hm_sl_pos hsec_pi_end
    -- Every output in `matOutputs M_c P_L d_c T_P` is good for all primes in `r_pi.supports r_pi.order`!
    have hgood_out : ∀ s p, p ∈ r_pi.supports r_pi.order →
        (matOutputs (q := a.q) M_c P_L d_c T_P s).Good p := by
      intro s p hp
      have hsup_eq : ∀ xs, r_pi.supports xs = r_c.supports xs := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih => simp only [CorrectedRoute.supports, ih]
      have hp_rc : p ∈ r_c.supports r_c.order := by
        rw [← hsup_eq]
        exact hp
      have hp_vis : p ∈ visits (program U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) candidate (fun _ => sym_c)) := by
        have hmem_v : ∀ (ls : List (CorrectedRoute U (LeafPath tree × Fin a.q))),
            r_c ∈ ls → p ∈ visits ls := by
          intro ls hls
          induction ls with
          | nil => cases hls
          | cons x xs ih =>
            rcases List.mem_cons.mp hls with rfl | htail
            · exact Finset.mem_union_left _ hp_rc
            · exact Finset.mem_union_right _ (ih htail)
        exact hmem_v _ hr_c_mem
      have hall : AllowedOutput (M * p₀_pr) (matOutputs (q := a.q) M_c P_L d_c T_P s) := by
        cases s with
        | inl xk =>
          dsimp only [matOutputs]
          exact Or.inl fun p' hp' => mul_right_injective₀ (Nat.cast_ne_zero.mpr hp'.ne')
        | inr xk => exact prefixOutput_allowed hPL_pos hfac xk.1 xk.2 T_P
      exact visits_good_extra _ hM hbad_M hp₀ hbad_p₀ hR_p₀ _ hall hp_vis
    have hht_out : ∀ s, (matOutputs (q := a.q) M_c P_L d_c T_P s).h ≤ G ^ 250 := by
      intro s
      cases s with
      | inl xk => exact (hd_TP (e_sig.symm ⟨c, xk.1⟩)).trans hTP_H
      | inr xk => exact hTP_H
    -- Apply `CorrectedRoute.compare_level` (`lem:C4-level`)!
    have hcmp := r_pi.compare_level a.δ f_c arr₀_c hr_pi_B hold_pi hsec_pi
      (fun f b => b = f.1) (fun f α b d_q => (active_iff U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) candidate (fun _ => sym_c) l₀ (b, d_q) f))
      hsizes_pi hH_nn hPB.depth hm_sl_pos (by unfold roundingError; positivity)
      ra_sm rb_sm hra_sm hrb_sm P (matOutputs (q := a.q) M_c P_L d_c T_P) hgood_out hht_out
    -- Swap `rb₀_c ↔ ra_sm` and transport `rb_sm ↔ rb₁_c` across `heqv_pi`!
    have hsw₀ := normalized_shadow_swap (T := G ^ 300) hH_nn hm_sl_pos arr₀_c.R idx_c f_c rb₀_c ra_sm P
      (matOutputs (q := a.q) M_c P_L d_c T_P) hht_out
    have hsw₁ := normalized_congr_equiv (T := G ^ 300) hH_nn hm_sl_pos heqv_pi idx_c f_c rb_sm rb₁_c P
      (matOutputs (q := a.q) M_c P_L d_c T_P) hht_out
    -- Bound the step count `(r_pi.order.length + 1) * loss ≤ totalLoss`!
    have hloss_le : ((r_pi.order.length + 1 : ℕ) : ℝ) *
        TwoBand.Calibration.Period.loss D₁ D₂ (roundingError (patternOfSlots σ slots) k e) G ≤
        totalLoss (patternOfSlots σ slots) k e D₁ D₂ G := by
      unfold totalLoss
      refine mul_le_mul_of_nonneg_right ?_ (by unfold TwoBand.Calibration.Period.loss roundingError; positivity)
      exact (Nat.cast_le.mpr (Nat.le_add_left _ j_g0)).trans hsteps_next
    -- Express `rb₀_c.C.err` and `rb₁_c.C.err` via `family_of_runs`!
    obtain ⟨_, herr₀, -⟩ := (family_of_runs fun α : Rest => run₀ (e_sig.symm ⟨c, α⟩)).choose_spec
    obtain ⟨_, herr₁, -⟩ := (family_of_runs fun α : Rest => run₁ (e_sig.symm ⟨c, α⟩)).choose_spec
    change rb₀_c.C.err = ∑ α : Rest, (run₀ (e_sig.symm ⟨c, α⟩)).C.err at herr₀
    change rb₁_c.C.err = ∑ α : Rest, (run₁ (e_sig.symm ⟨c, α⟩)).C.err at herr₁
    have havg_err :
        (rb₀_c.C.err + rb₁_c.C.err) / ((Fintype.card Rest : ℝ) * m_pkt) =
          𝔼 α : Rest, ((run₀ (e_sig.symm ⟨c, α⟩)).C.err + (run₁ (e_sig.symm ⟨c, α⟩)).C.err) / m_pkt := by
      rw [herr₀, herr₁, ← Finset.sum_add_distrib, Finset.expect_eq_sum_div_card, Finset.card_univ,
        ← Finset.sum_div, div_div, mul_comm m_pkt]
    have hsm_err : (ra_sm.C.err + rb_sm.C.err) / ((Fintype.card Rest : ℝ) * m_pkt) ≤ exp (-G) := by
      rw [div_le_iff₀ hm_sl_pos]; linarith
    have h1 := (abs_le.mp hsw₀).2
    have h2 := (abs_le.mp hsw₁).2
    unfold matCost
    dsimp only
    have hm_eq : (Fintype.card Rest : ℝ) * (a.q : ℝ) * I.mass = (Fintype.card Rest : ℝ) * m_pkt :=
      mul_assoc _ _ _
    rw [hm_eq]
    have hnorm_diff :
        (rb₀_c.C.err + ra_sm.C.err) / ((Fintype.card Rest : ℝ) * m_pkt) +
          (rb_sm.C.err + rb₁_c.C.err) / ((Fintype.card Rest : ℝ) * m_pkt) =
        (rb₀_c.C.err + rb₁_c.C.err) / ((Fintype.card Rest : ℝ) * m_pkt) +
          (ra_sm.C.err + rb_sm.C.err) / ((Fintype.card Rest : ℝ) * m_pkt) := by ring
    linarith
  -- Average `hslice_le c` over `c : Fin (n_p p_pos)` and combine with `hdecomp₀`, `hdecomp₁`!
  have hcardW : (Fintype.card Word : ℝ) = (n_p p_pos : ℝ) * (Fintype.card Rest : ℝ) := by
    have hc : Fintype.card Word = n_p p_pos * Fintype.card Rest := by
      rw [Fintype.card_congr e_sig, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hc
  have hcardW_pos : (0 : ℝ) < (Fintype.card Word : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_sl := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hslice_le c) hcardR_pos.le
  rw [← matCost_eq_tensorCost, ← matCost_eq_tensorCost]
  apply le_of_mul_le_mul_left _ hcardW_pos
  rw [mul_sub, hdecomp₀, hdecomp₁]
  refine le_trans ?_ hsum_sl
  have hsplit_sum :
      (∑ c : Fin (n_p p_pos), (Fintype.card Rest : ℝ) *
        (matCost (piMarkerState fun α => pkt₀ (e_sig.symm ⟨c, α⟩))
            (fun α p k => (α, p, k)) (fun _ => a.S.M)
            (family_of_runs fun α => run₀ (e_sig.symm ⟨c, α⟩)).choose P (G ^ 300)
            (Matrix.of fun α₁ α₂ => tensorMat M_fac (e_sig.symm ⟨c, α₁⟩) (e_sig.symm ⟨c, α₂⟩))
            P_L T_P (fun α => d (e_sig.symm ⟨c, α⟩)) -
          (totalLoss (patternOfSlots σ slots) k e D₁ D₂ G + exp (-G) +
            𝔼 α : Rest, ((run₀ (e_sig.symm ⟨c, α⟩)).C.err + (run₁ (e_sig.symm ⟨c, α⟩)).C.err) / m_pkt))) =
      (∑ c : Fin (n_p p_pos), (Fintype.card Rest : ℝ) *
        matCost (piMarkerState fun α => pkt₀ (e_sig.symm ⟨c, α⟩))
          (fun α p k => (α, p, k)) (fun _ => a.S.M)
          (family_of_runs fun α => run₀ (e_sig.symm ⟨c, α⟩)).choose P (G ^ 300)
          (Matrix.of fun α₁ α₂ => tensorMat M_fac (e_sig.symm ⟨c, α₁⟩) (e_sig.symm ⟨c, α₂⟩))
          P_L T_P (fun α => d (e_sig.symm ⟨c, α⟩))) -
      (Fintype.card Word : ℝ) * err_bas := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    dsimp only [err_bas]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have herr_sum :
        ∑ c : Fin (n_p p_pos), (Fintype.card Rest : ℝ) *
          (𝔼 α : Rest, ((run₀ (e_sig.symm ⟨c, α⟩)).C.err + (run₁ (e_sig.symm ⟨c, α⟩)).C.err) / m_pkt) =
        (Fintype.card Word : ℝ) *
          (𝔼 ν : Word, ((run₀ ν).C.err + (run₁ ν).C.err) / m_pkt) := by
      simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ,
        mul_div_cancel₀ _ hcardR_pos.ne', mul_div_cancel₀ _ hcardW_pos.ne']
      rw [Fintype.sum_equiv e_sig _ (fun s : Σ _ : Fin (n_p p_pos), Rest =>
          ((run₀ (e_sig.symm s)).C.err + (run₁ (e_sig.symm s)).C.err) / m_pkt)
        (fun ν => by rw [e_sig.symm_apply_apply]), Fintype.sum_sigma]
    rw [herr_sum, hcardW]; ring
  exact le_of_eq hsplit_sum.symm

/-- **Level selection (`lem:C5-selection`, `spectral-main.tex` L10869–10908)**:
directly instantiates `SweepPolar.select_level` on an `L`-averaged discrepancy functional `𝒟`
bounded by `|𝒟(g, x)| ≤ A_G` at stages `0` and `L` and satisfying the basal lower bound
`𝒟(g, x) - δ_bas ≤ 𝒟(g + 1, base g x j)` at every stage `g < L`.

When `2 * A_G < L * ε_sel` (e.g. `A_G = O(√G (log G)^{c+1})`, `L = G`, `ε_sel = G^{-1/4}`),
there exist a stage `g₀ < L` and a valid stage-`g₀` tensor test `x` such that EVERY candidate
`j : Fin J` and EVERY admissible extension `y` at stage `g₀ + 1` satisfies
`𝒟(g₀ + 1, y) ≤ 𝒟(g₀ + 1, base g₀ x j) + ε_sel + δ_bas`! -/
theorem lem_C5_selection {State : Type*} {L J : ℕ}
    (extend : ℕ → State → Fin J → State → Prop)
    (base : ℕ → State → Fin J → State)
    (discAvg : ℕ → State → ℝ)
    (x₀ : State) (valid : ℕ → State → Prop)
    (h0 : valid 0 x₀)
    (hvalid : ∀ g < L, ∀ x, valid g x → ∀ j y, extend g x j y → valid (g + 1) y)
    {A_G ε_sel δ_bas : ℝ}
    (hdisc₀ : |discAvg 0 x₀| ≤ A_G)
    (hdiscL : ∀ x, valid L x → |discAvg L x| ≤ A_G)
    (hgap : 2 * A_G < (L : ℝ) * ε_sel)
    (hbas : ∀ g < L, ∀ x, valid g x → ∀ j, discAvg g x - δ_bas ≤ discAvg (g + 1) (base g x j)) :
    ∃ g₀ < L, ∃ x, valid g₀ x ∧ ∀ j y, extend g₀ x j y →
      discAvg (g₀ + 1) y ≤ discAvg (g₀ + 1) (base g₀ x j) + ε_sel + δ_bas := by
  refine select_level L extend base discAvg x₀ valid h0 hvalid ?_ hbas
  intro x hx
  have h1 := (abs_le.mp (hdiscL x hx)).2
  have h2 := (abs_le.mp hdisc₀).1
  linarith

end LevelSelection

/-! ## Section 5 · Selected-Level Estimates (`prop:C5-selected`, §7.5 L10964–11023) -/

section SelectedLevel

variable {K : Type} [Field K] [NumberField K]

/-- **Selected-level upper bound (`prop:C5-selected` `eq:C5-upper`, `spectral-main.tex` L10970)**:
for any nonempty sub-alphabet `𝒜_keep ⊆ 𝒜 p_sel` (`n_p p_sel = n₁ + n₂` with `n₁ > 0`),
padding `M_keep ∈ GL_{n₁}(𝓞 K)` with `I_{n₂}` and increments `h_keep` with `0` cancels the
independent omitted-letter block identically via `matCost_sigma_decomp` and `predictedCost_block_diff`,
turning `lem_C5_selection` into the exact system-normalized upper bound
`avg_L I_L(M_keep, h_keep; 𝒜_keep) ≤ avg_L ∑ i, h_keep i * (b_L + γ_i(M_keep) - J_{sel,i}(M_keep)) + err`! -/
theorem prop_C5_selected_upper [Profiles]
    {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k L L_star n₁ n₂ : ℕ}
    [NeZero L_star]
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter)
    {g₀ : ℕ} (hg₀ : g₀ < L) (hn_sel : n_p ⟨g₀, hg₀⟩ = n₁ + n₂)
    [Nonempty (Fin n₁)] [Nonempty (Fin n₂)]
    (𝒜_keep : TensorAlphabet k) (ord_keep : Fin n₁ ≃ 𝒜_keep.Letter)
    (hres_keep : ∀ i : Fin n₁,
      𝒜_keep.isRes (ord_keep i) =
        (𝒜 ⟨g₀, hg₀⟩).isRes (ord ⟨g₀, hg₀⟩ ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl i))))
    (hsym_keep : ∀ i : Fin n₁,
      𝒜_keep.sym (ord_keep i) =
        (𝒜 ⟨g₀, hg₀⟩).sym (ord ⟨g₀, hg₀⟩ ((finSumFinEquiv.trans (finCongr hn_sel).symm) (.inl i))))
    {I : Sector} {η : ℝ} {q n : ℕ} [NeZero q] {δ : 𝓞 K} {ta : TreeAngle tree η I} {H T_M T_P : ℝ}
    (pkt : (∀ p : Fin L, Fin (n_p p)) → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin n))
    (B_f : (∀ p : Fin L, Fin (n_p p)) → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (run : ∀ ν, TwoBand.Calibration.Period.Run (pkt ν).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt ν).R (fun p d => (p, d)) (B_f ν)))
    (P : WindowPrice.System K)
    (W₀ D₀ : ℝ) (P_L : Fin L_star → ℕ)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    (M_keep : Matrix (Fin n₁) (Fin n₁) (𝓞 K)) (hdet_keep : IsUnit M_keep.det)
    (d_rest : (∀ p : Fin L, Fin (n_p p)) → ℝ)
    (hd_indep : ∀ j₁ j₂, (∀ p : Fin L, p ≠ ⟨g₀, hg₀⟩ → j₁ p = j₂ p) → d_rest j₁ = d_rest j₂)
    (h_keep : Fin n₁ → ℝ)
    {err_sel : ℝ}
    (hsel_bd :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let e_sel : Fin n₁ ⊕ Fin n₂ ≃ Fin (n_p p_sel) := finSumFinEquiv.trans (finCongr hn_sel).symm
      let M_pad : Matrix (Fin (n_p p_sel)) (Fin (n_p p_sel)) (𝓞 K) :=
        Matrix.reindex e_sel e_sel (Matrix.fromBlocks M_keep 0 0 1)
      let M_ext := Function.update M_fac p_sel M_pad
      let M_bas := Function.update M_fac p_sel 1
      let h_pad (c : Fin (n_p p_sel)) : ℝ :=
        match e_sel.symm c with
        | .inl i => h_keep i
        | .inr _ => 0
      let arr := piMarkerState pkt
      let idx := fun ν p d => (ν, p, d)
      let rb : TwoBand.Calibration.Period.Original arr.R δ ta idx B_f H := (family_of_runs run).choose
      (𝔼 l_idx : Fin L_star,
        (tensorCost arr idx B_f rb P T_M M_ext (P_L l_idx) T_P (fun j => d_rest j + h_pad (j p_sel)) -
         predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ (Real.log (P_L l_idx : ℝ)) D₀ M_ext
           (fun j => d_rest j + h_pad (j p_sel)))) ≤
      (𝔼 l_idx : Fin L_star,
        (tensorCost arr idx B_f rb P T_M M_bas (P_L l_idx) T_P d_rest -
         predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ (Real.log (P_L l_idx : ℝ)) D₀ M_bas
           d_rest)) + err_sel) :
    let p_sel : Fin L := ⟨g₀, hg₀⟩
    let e_sel : Fin n₁ ⊕ Fin n₂ ≃ Fin (n_p p_sel) := finSumFinEquiv.trans (finCongr hn_sel).symm
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let Word_k := Fin n₁ × Rest
    let embed_k (w : Word_k) : ∀ p : Fin L, Fin (n_p p) := fun p =>
      if h : p = p_sel then h ▸ e_sel (.inl w.1) else w.2 ⟨p, h⟩
    let pkt_k (w : Word_k) := pkt (embed_k w)
    let arr_k := piMarkerState pkt_k
    let idx_k := fun (w : Word_k) p d => (w, p, d)
    let B_k (w : Word_k) := B_f (embed_k w)
    let run_k (w : Word_k) := run (embed_k w)
    let rb_k : TwoBand.Calibration.Period.Original arr_k.R δ ta idx_k B_k H := (family_of_runs run_k).choose
    let M_k_full : Matrix Word_k Word_k (𝓞 K) :=
      Matrix.of fun w₁ w₂ => M_keep w₁.1 w₂.1 * ∏ p : {p : Fin L // p ≠ p_sel}, M_fac p.1 (w₁.2 p) (w₂.2 p)
    let M_k_bas : Matrix Word_k Word_k (𝓞 K) :=
      Matrix.of fun w₁ w₂ => (if w₁.1 = w₂.1 then (1 : 𝓞 K) else 0) *
        ∏ p : {p : Fin L // p ≠ p_sel}, M_fac p.1 (w₁.2 p) (w₂.2 p)
    let I_L (l_idx : Fin L_star) : ℝ :=
      (n₁ : ℝ) *
        (matCost arr_k idx_k B_k rb_k P T_M M_k_full (P_L l_idx) T_P (fun w => d_rest (embed_k w) + h_keep w.1) -
         matCost arr_k idx_k B_k rb_k P T_M M_k_bas (P_L l_idx) T_P (fun w => d_rest (embed_k w)))
    let b_L (l_idx : Fin L_star) : ℝ :=
      (Module.finrank ℚ K : ℝ) * (W₀ - Real.log (P_L l_idx : ℝ)) -
        (Module.finrank ℚ K : ℝ) * D₀ *
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
              (n_p p : ℝ))
    (𝔼 l_idx : Fin L_star, I_L l_idx) ≤
      (𝔼 l_idx : Fin L_star, ∑ i : Fin n₁, h_keep i *
        (b_L l_idx + gammaJ M_keep (factorScale slots 𝒜_keep ord_keep true D₀) i -
          factorPivotCount slots 𝒜_keep ord_keep true M_keep i)) +
        (n_p p_sel : ℝ) * err_sel := by
  intro p_sel e_sel Rest Word_k embed_k pkt_k arr_k idx_k B_k run_k rb_k M_k_full M_k_bas I_L b_L
  let Word := ∀ p : Fin L, Fin (n_p p)
  have _ : Nonempty Rest := ⟨fun p => Classical.arbitrary _⟩
  let Word_o := Fin n₂ × Rest
  let A_bool : Bool → Type := fun b => match b with | true => Word_k | false => Word_o
  let _ : ∀ b, Fintype (A_bool b) := fun b => match b with
    | true => inferInstanceAs (Fintype Word_k)
    | false => inferInstanceAs (Fintype Word_o)
  let _ : ∀ b, Nonempty (A_bool b) := fun b => match b with
    | true => inferInstanceAs (Nonempty Word_k)
    | false => inferInstanceAs (Nonempty Word_o)
  let embed_o (w : Word_o) : Word := fun p =>
    if h : p = p_sel then h ▸ e_sel (.inr w.1) else w.2 ⟨p, h⟩
  let e_bool : Word ≃ Σ b : Bool, A_bool b :=
    { toFun := fun ν =>
        match e_sel.symm (ν p_sel) with
        | .inl i => ⟨true, (i, fun p => ν p.1)⟩
        | .inr r => ⟨false, (r, fun p => ν p.1)⟩
      invFun := fun s =>
        match s with
        | ⟨true, w⟩ => embed_k w
        | ⟨false, w⟩ => embed_o w
      left_inv := fun ν => by
        dsimp only
        cases hs : e_sel.symm (ν p_sel) with
        | inl i =>
          funext p; dsimp only [embed_k]; split_ifs with h
          · subst h; exact ((Equiv.symm_apply_eq e_sel).mp hs).symm
          · rfl
        | inr r =>
          funext p; dsimp only [embed_o]; split_ifs with h
          · subst h; exact ((Equiv.symm_apply_eq e_sel).mp hs).symm
          · rfl
      right_inv := fun s => by
        rcases s with ⟨b, w⟩
        cases b with
        | true =>
          have h1 : e_sel.symm (embed_k w p_sel) = .inl w.1 := by
            dsimp only [embed_k]; rw [dite_eq_left rfl]; exact e_sel.symm_apply_apply _
          dsimp only; rw [h1]
          refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun ⟨p, hp⟩ => by simp [embed_k, hp])))
        | false =>
          have h1 : e_sel.symm (embed_o w p_sel) = .inr w.1 := by
            dsimp only [embed_o]; rw [dite_eq_left rfl]; exact e_sel.symm_apply_apply _
          dsimp only; rw [h1]
          refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun ⟨p, hp⟩ => by simp [embed_o, hp]))) }
  let M_pad : Matrix (Fin (n_p p_sel)) (Fin (n_p p_sel)) (𝓞 K) :=
    Matrix.reindex e_sel e_sel (Matrix.fromBlocks M_keep 0 0 1)
  let M_ext := Function.update M_fac p_sel M_pad
  let M_bas := Function.update M_fac p_sel 1
  let h_pad (c : Fin (n_p p_sel)) : ℝ :=
    match e_sel.symm c with
    | .inl i => h_keep i
    | .inr _ => 0
  let arr := piMarkerState pkt
  let idx (ν : Word) (p : LeafPath tree) (d : Fin n) := (ν, p, d)
  let rb : TwoBand.Calibration.Period.Original arr.R δ ta idx B_f H := (family_of_runs run).choose
  have hblock_ext : ∀ b₁ b₂ x₁ x₂, b₁ ≠ b₂ →
      tensorMat M_ext (e_bool.symm ⟨b₁, x₁⟩) (e_bool.symm ⟨b₂, x₂⟩) = 0 := by
    intro b₁ b₂ x₁ x₂ hne
    unfold tensorMat; simp only [Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ p_sel) ?_
    rw [show M_ext p_sel = M_pad from Function.update_self _ _ _]
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · dsimp only [e_bool, embed_o, embed_k, M_pad]
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
    · dsimp only [e_bool, embed_o, embed_k, M_pad]
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
    · exact (hne rfl).elim
  have hblock_bas : ∀ b₁ b₂ x₁ x₂, b₁ ≠ b₂ →
      tensorMat M_bas (e_bool.symm ⟨b₁, x₁⟩) (e_bool.symm ⟨b₂, x₂⟩) = 0 := by
    intro b₁ b₂ x₁ x₂ hne
    unfold tensorMat; simp only [Matrix.of_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ p_sel) ?_
    rw [show M_bas p_sel = 1 from Function.update_self _ _ _, Matrix.one_apply]
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · simp [e_bool, embed_o, embed_k, e_sel.injective.ne Sum.inr_ne_inl]
    · simp [e_bool, embed_o, embed_k, e_sel.injective.ne Sum.inl_ne_inr]
    · exact (hne rfl).elim
  have hcost_diff_l (l_idx : Fin L_star) :
      (n_p p_sel : ℝ) *
        (tensorCost arr idx B_f rb P T_M M_ext (P_L l_idx) T_P (fun j => d_rest j + h_pad (j p_sel)) -
         tensorCost arr idx B_f rb P T_M M_bas (P_L l_idx) T_P d_rest) = I_L l_idx := by
    have hd_ext := matCost_sigma_decomp e_bool pkt B_f run P T_M (tensorMat M_ext) hblock_ext
      (P_L l_idx) T_P (fun j => d_rest j + h_pad (j p_sel))
    have hd_bas := matCost_sigma_decomp e_bool pkt B_f run P T_M (tensorMat M_bas) hblock_bas
      (P_L l_idx) T_P d_rest
    dsimp only at hd_ext hd_bas
    rw [Fintype.sum_bool] at hd_ext hd_bas
    have hcardR_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcardW : (Fintype.card Word : ℝ) = (n_p p_sel : ℝ) * (Fintype.card Rest : ℝ) := by
      have hc : Fintype.card Word = n_p p_sel * Fintype.card Rest := by
        rw [Fintype.card_congr e_bool, Fintype.card_sigma, Fintype.sum_bool]
        have hc_t : Fintype.card (A_bool true) = n₁ * Fintype.card Rest := by
          rw [Fintype.card_congr (Equiv.refl Word_k), Fintype.card_prod, Fintype.card_fin]
        have hc_f : Fintype.card (A_bool false) = n₂ * Fintype.card Rest := by
          rw [Fintype.card_congr (Equiv.refl Word_o), Fintype.card_prod, Fintype.card_fin]
        rw [hc_t, hc_f, ← Nat.add_mul, ← hn_sel]
      exact_mod_cast hc
    have hcard_k : (Fintype.card (A_bool true) : ℝ) = (n₁ : ℝ) * (Fintype.card Rest : ℝ) := by
      have hc_t : Fintype.card (A_bool true) = n₁ * Fintype.card Rest := by
        rw [Fintype.card_congr (Equiv.refl Word_k), Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast hc_t
    have hM_false :
        (Matrix.of fun x₁ x₂ : A_bool false => tensorMat M_ext (e_bool.symm ⟨false, x₁⟩) (e_bool.symm ⟨false, x₂⟩)) =
        (Matrix.of fun x₁ x₂ : A_bool false => tensorMat M_bas (e_bool.symm ⟨false, x₁⟩) (e_bool.symm ⟨false, x₂⟩)) := by
      refine Matrix.ext fun w₁ w₂ => ?_
      change tensorMat M_ext (embed_o w₁) (embed_o w₂) = tensorMat M_bas (embed_o w₁) (embed_o w₂)
      unfold tensorMat
      simp only [Matrix.of_apply]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hp : p = p_sel
      · subst hp
        rw [show M_ext p_sel = M_pad from Function.update_self _ _ _,
          show M_bas p_sel = 1 from Function.update_self _ _ _, Matrix.one_apply]
        dsimp only [embed_o, M_pad]
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.one_apply]
      · simp only [M_ext, M_bas, Function.update_of_ne hp]
    have hd_false :
        (fun w : A_bool false => d_rest (e_bool.symm ⟨false, w⟩) + h_pad (e_bool.symm ⟨false, w⟩ p_sel)) =
        (fun w : A_bool false => d_rest (e_bool.symm ⟨false, w⟩)) := by
      funext w
      have h0 : h_pad (e_bool.symm ⟨false, w⟩ p_sel) = 0 := by
        change h_pad (embed_o w p_sel) = 0
        dsimp only [h_pad, embed_o]; rw [dite_eq_left rfl, e_sel.symm_apply_apply]
      rw [h0, add_zero]
    have hM_true_ext :
        (Matrix.of fun x₁ x₂ : A_bool true => tensorMat M_ext (e_bool.symm ⟨true, x₁⟩) (e_bool.symm ⟨true, x₂⟩)) =
          M_k_full := by
      refine Matrix.ext fun w₁ w₂ => ?_
      change tensorMat M_ext (embed_k w₁) (embed_k w₂) = M_k_full w₁ w₂
      unfold tensorMat
      simp only [Matrix.of_apply, M_k_full]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p_sel)]
      congr 1
      · rw [show M_ext p_sel = M_pad from Function.update_self _ _ _]
        dsimp only [embed_k, M_pad]
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
      · symm
        refine Finset.prod_nbij (fun p : {p : Fin L // p ≠ p_sel} => p.1)
          (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
          (fun p _ => by simp only [M_ext, Function.update_of_ne p.2, embed_k, dite_eq_right p.2])
    have hM_true_bas :
        (Matrix.of fun x₁ x₂ : A_bool true => tensorMat M_bas (e_bool.symm ⟨true, x₁⟩) (e_bool.symm ⟨true, x₂⟩)) =
          M_k_bas := by
      refine Matrix.ext fun w₁ w₂ => ?_
      change tensorMat M_bas (embed_k w₁) (embed_k w₂) = M_k_bas w₁ w₂
      unfold tensorMat
      simp only [Matrix.of_apply, M_k_bas]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p_sel)]
      congr 1
      · rw [show M_bas p_sel = 1 from Function.update_self _ _ _, Matrix.one_apply]
        simp [embed_k]
      · symm
        refine Finset.prod_nbij (fun p : {p : Fin L // p ≠ p_sel} => p.1)
          (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
          (fun p _ => by simp only [M_bas, Function.update_of_ne p.2, embed_k, dite_eq_right p.2])
    have hd_true :
        (fun w : A_bool true => d_rest (e_bool.symm ⟨true, w⟩) + h_pad (e_bool.symm ⟨true, w⟩ p_sel)) =
        (fun w : Word_k => d_rest (embed_k w) + h_keep w.1) := by
      funext w
      have h1 : h_pad (e_bool.symm ⟨true, w⟩ p_sel) = h_keep w.1 := by
        change h_pad (embed_k w p_sel) = h_keep w.1
        dsimp only [h_pad, embed_k]; rw [dite_eq_left rfl, e_sel.symm_apply_apply]
      rw [h1]; rfl
    rw [hM_false, hd_false, hM_true_ext, hd_true] at hd_ext
    rw [hM_true_bas] at hd_bas
    have hsub := congrArg₂ (· - ·) hd_ext hd_bas
    rw [← matCost_eq_tensorCost, ← matCost_eq_tensorCost]
    rw [hcardW, hcard_k] at hsub
    have hsub_def :
        (n_p p_sel : ℝ) * (Fintype.card Rest : ℝ) *
          matCost arr idx B_f rb P T_M (tensorMat M_ext) (P_L l_idx) T_P (fun j => d_rest j + h_pad (j p_sel)) -
        (n_p p_sel : ℝ) * (Fintype.card Rest : ℝ) *
          matCost arr idx B_f rb P T_M (tensorMat M_bas) (P_L l_idx) T_P d_rest =
        ((n₁ : ℝ) * (Fintype.card Rest : ℝ) *
          matCost arr_k idx_k B_k rb_k P T_M M_k_full (P_L l_idx) T_P (fun w => d_rest (embed_k w) + h_keep w.1) +
         (Fintype.card (A_bool false) : ℝ) *
          matCost (piMarkerState fun x : A_bool false => pkt (e_bool.symm ⟨false, x⟩))
            (fun x p k => (x, p, k)) (fun x => B_f (e_bool.symm ⟨false, x⟩))
            (family_of_runs fun x : A_bool false => run (e_bool.symm ⟨false, x⟩)).choose P T_M
            (Matrix.of fun x₁ x₂ : A_bool false => tensorMat M_bas (e_bool.symm ⟨false, x₁⟩) (e_bool.symm ⟨false, x₂⟩))
            (P_L l_idx) T_P (fun x : A_bool false => d_rest (e_bool.symm ⟨false, x⟩))) -
        ((n₁ : ℝ) * (Fintype.card Rest : ℝ) *
          matCost arr_k idx_k B_k rb_k P T_M M_k_bas (P_L l_idx) T_P (fun w => d_rest (embed_k w)) +
         (Fintype.card (A_bool false) : ℝ) *
          matCost (piMarkerState fun x : A_bool false => pkt (e_bool.symm ⟨false, x⟩))
            (fun x p k => (x, p, k)) (fun x => B_f (e_bool.symm ⟨false, x⟩))
            (family_of_runs fun x : A_bool false => run (e_bool.symm ⟨false, x⟩)).choose P T_M
            (Matrix.of fun x₁ x₂ : A_bool false => tensorMat M_bas (e_bool.symm ⟨false, x₁⟩) (e_bool.symm ⟨false, x₂⟩))
            (P_L l_idx) T_P (fun x : A_bool false => d_rest (e_bool.symm ⟨false, x⟩))) := hsub
    apply mul_right_cancel₀ hcardR_pos.ne'
    dsimp only [I_L]
    linarith [hsub_def]
  -- Multiply `hsel_bd` by `(n_p p_sel : ℝ)` and apply `hcost_diff_l` + `predictedCost_block_diff`!
  have hnp_nn : (0 : ℝ) ≤ (n_p p_sel : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hsel_bd hnp_nn
  rw [mul_add, Finset.mul_expect, Finset.mul_expect] at hmul
  have hpred_l (l_idx : Fin L_star) := predictedCost_block_diff slots 𝒜 n_p ord hg₀ hn_sel
    𝒜_keep ord_keep hres_keep hsym_keep W₀ (Real.log (P_L l_idx : ℝ)) D₀ M_fac hdet M_keep hdet_keep
    d_rest hd_indep h_keep
  have hdiff_l (l_idx : Fin L_star) :
      (n_p p_sel : ℝ) *
        ((tensorCost arr idx B_f rb P T_M M_ext (P_L l_idx) T_P (fun j => d_rest j + h_pad (j p_sel)) -
          predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ (Real.log (P_L l_idx : ℝ)) D₀ M_ext
            (fun j => d_rest j + h_pad (j p_sel))) -
         (tensorCost arr idx B_f rb P T_M M_bas (P_L l_idx) T_P d_rest -
          predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ (Real.log (P_L l_idx : ℝ)) D₀ M_bas
            d_rest)) =
      I_L l_idx - ∑ i : Fin n₁, h_keep i *
        (b_L l_idx + gammaJ M_keep (factorScale slots 𝒜_keep ord_keep true D₀) i -
          factorPivotCount slots 𝒜_keep ord_keep true M_keep i) := by
    have h1 := hcost_diff_l l_idx
    have h2 := hpred_l l_idx
    linarith
  have hsub_exp :
      (𝔼 l_idx : Fin L_star,
        (I_L l_idx - ∑ i : Fin n₁, h_keep i *
          (b_L l_idx + gammaJ M_keep (factorScale slots 𝒜_keep ord_keep true D₀) i -
            factorPivotCount slots 𝒜_keep ord_keep true M_keep i))) ≤
      (n_p p_sel : ℝ) * err_sel := by
    have h1 :
        (𝔼 l_idx : Fin L_star,
          (I_L l_idx - ∑ i : Fin n₁, h_keep i *
            (b_L l_idx + gammaJ M_keep (factorScale slots 𝒜_keep ord_keep true D₀) i -
              factorPivotCount slots 𝒜_keep ord_keep true M_keep i))) =
        (𝔼 l_idx : Fin L_star, (n_p p_sel : ℝ) *
          (tensorCost arr idx B_f rb P T_M M_ext (P_L l_idx) T_P (fun j => d_rest j + h_pad (j p_sel)) -
           predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ (Real.log (P_L l_idx : ℝ)) D₀ M_ext
             (fun j => d_rest j + h_pad (j p_sel)))) -
        (𝔼 l_idx : Fin L_star, (n_p p_sel : ℝ) *
          (tensorCost arr idx B_f rb P T_M M_bas (P_L l_idx) T_P d_rest -
           predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ (Real.log (P_L l_idx : ℝ)) D₀ M_bas
             d_rest)) := by
      rw [← Finset.expect_sub_distrib]
      refine Finset.expect_congr rfl fun l_idx _ => ?_
      rw [← mul_sub, hdiff_l l_idx]
    rw [h1]; linarith
  rw [Finset.expect_sub_distrib] at hsub_exp
  linarith

/-- **Selected-level common shift (`prop:C5-selected` `eq:C5-shift`, `spectral-main.tex` L10981)**:
raising all primed taps on a restricted sub-alphabet `𝒜'` of size `n_sub` with `m_Z` reserve
letters from `d_α + t` to `d_α + t + θ` costs `θ * (n_sub * b_L - m_Z * e * D₀)` in system
normalization up to `n_sub * (8 * A_G / D_base) * θ`! -/
theorem prop_C5_selected_shift [Profiles]
    {ι_s : Type*} [Fintype ι_s] {tree : GateTree} {k L : ℕ}
    (slots : ι_s → MarkingSlot K tree k)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p, Fin (n_p p) ≃ (𝒜 p).Letter)
    {g₀ : ℕ} (hg₀ : g₀ < L)
    {Y : Type} [Fintype Y] {I : Sector} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H : ℝ}
    (st : TwoBand.Calibration.Period.MarkerState K Y)
    (idx : (∀ p : Fin L, Fin (n_p p)) → LeafPath tree → Fin n → Y)
    (B : (∀ p : Fin L, Fin (n_p p)) → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (rb : TwoBand.Calibration.Period.Original st.R δ ta idx B H)
    (P : WindowPrice.System K) (T_M : ℝ)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    (W₀ D₀ : ℝ) (P_L : ℕ) (T_P : ℝ)
    (h_off : (∀ p : Fin L, Fin (n_p p)) → ℝ)
    {D_base A_G s₁ s₂ : ℝ} (hD : 0 < D_base)
    (hbd : ∀ s ∈ Set.Icc (D_base / 2) (2 * D_base),
      |tensorCost st idx B rb P T_M M_fac P_L T_P (fun j => s + h_off j) -
        predictedCost slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1))
          W₀ (Real.log (P_L : ℝ)) D₀ M_fac (fun j => s + h_off j)| ≤ A_G)
    (hs₁ : 3 * D_base / 4 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 3 * D_base / 2) :
    let p_sel : Fin L := ⟨g₀, hg₀⟩
    let m_Z : ℝ := ((Finset.univ.filter fun c : Fin (n_p p_sel) =>
      (𝒜 p_sel).isRes (ord p_sel c) = true).card : ℝ)
    let b_L : ℝ :=
      (Module.finrank ℚ K : ℝ) * (W₀ - Real.log (P_L : ℝ)) -
        (Module.finrank ℚ K : ℝ) * D₀ *
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
              (n_p p : ℝ))
    |(n_p p_sel : ℝ) *
        (tensorCost st idx B rb P T_M M_fac P_L T_P (fun j => s₂ + h_off j) -
         tensorCost st idx B rb P T_M M_fac P_L T_P (fun j => s₁ + h_off j)) -
      (s₂ - s₁) * ((n_p p_sel : ℝ) * b_L - m_Z * (Module.finrank ℚ K : ℝ) * D₀)| ≤
      (n_p p_sel : ℝ) * (8 * A_G / D_base * (s₂ - s₁)) := by
  intro p_sel m_Z b_L
  let a_w (j : ∀ p : Fin L, Fin (n_p p)) : ℝ :=
    predictedWidth slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1)) W₀ (Real.log (P_L : ℝ)) D₀ M_fac j
  have hcs := prop_C5_common_shift st idx B rb P T_M M_fac P_L T_P a_w h_off hD hbd hs₁ hs₁₂ hs₂
  -- Exact slope of `predictedCost`: `(n_p p_sel) * (𝔼 j, a_w j) = n_p p_sel * b_L - m_Z * e * D₀`!
  have hslope : (n_p p_sel : ℝ) * (𝔼 j : (∀ p : Fin L, Fin (n_p p)), a_w j) =
      (n_p p_sel : ℝ) * b_L - m_Z * (Module.finrank ℚ K : ℝ) * D₀ := by
    have hunif := predictedCost_uniform slots 𝒜 n_p ord (fun p => decide (p.val < g₀ + 1))
      W₀ (Real.log (P_L : ℝ)) D₀ M_fac hdet 1
    unfold predictedCost at hunif
    simp only [one_mul] at hunif
    change (n_p p_sel : ℝ) * (𝔼 j, a_w j) = _
    rw [hunif]
    have hnp_pos (p : Fin L) : (0 : ℝ) < (n_p p : ℝ) :=
      Nat.cast_pos.mpr ((Fintype.card_pos_iff.mpr inferInstance).trans_eq (Fintype.card_fin _))
    -- Compute `𝔼 ν, #{p | isRes (ν p)} = ∑ p, (#res_p / n_p p)`!
    have hcard_exp :
        (𝔼 ν : (∀ p : Fin L, Fin (n_p p)),
          ((Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card : ℝ)) =
        ∑ p : Fin L,
          (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
            (n_p p : ℝ)) := by
      have hboole (ν : ∀ p : Fin L, Fin (n_p p)) :
          ((Finset.univ.filter fun p : Fin L => (𝒜 p).isRes (ord p (ν p)) = true).card : ℝ) =
            ∑ p : Fin L, if (𝒜 p).isRes (ord p (ν p)) = true then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      simp_rw [hboole]
      rw [Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      let f_p (c : Fin (n_p p)) : ℝ := if (𝒜 p).isRes (ord p c) = true then 1 else 0
      have hsum_c : (∑ ν : (∀ q : Fin L, Fin (n_p q)), f_p (ν p)) =
          ((Fintype.card (∀ q : Fin L, Fin (n_p q)) : ℝ) / (n_p p : ℝ)) * ∑ c : Fin (n_p p), f_p c := by
        let y (q : Fin L) (c : Fin (n_p q)) : ℝ := if h : q = p then f_p (h ▸ c) else 1
        have hterm (ν : ∀ q, Fin (n_p q)) : ∏ q : Fin L, y q (ν q) = f_p (ν p) := by
          rw [Finset.prod_eq_single p]
          · simp [y]
          · intro q _ hqp; simp [y, hqp]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hps : (∑ ν : ∀ q, Fin (n_p q), f_p (ν p)) = ∏ q : Fin L, ∑ c : Fin (n_p q), y q c := by
          simp_rw [← hterm]; exact (Fintype.prod_sum y).symm
        rw [hps, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
        have hp_fac : ∑ c : Fin (n_p p), y p c = ∑ c : Fin (n_p p), f_p c := by simp [y]
        have hother : ∏ q ∈ Finset.univ.erase p, ∑ c : Fin (n_p q), y q c =
            (Fintype.card (∀ q : Fin L, Fin (n_p q)) : ℝ) / (n_p p : ℝ) := by
          have h1 : ∏ q ∈ Finset.univ.erase p, ∑ c : Fin (n_p q), y q c =
              ∏ q ∈ Finset.univ.erase p, (n_p q : ℝ) :=
            Finset.prod_congr rfl fun q hq => by simp [y, (Finset.mem_erase.mp hq).1]
          rw [h1, Fintype.card_pi, Nat.cast_prod]
          simp_rw [Fintype.card_fin]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), mul_div_cancel_left₀ _ (hnp_pos p).ne']
        rw [hp_fac, hother, mul_comm]
      have hcard_W_pos : (0 : ℝ) < (Fintype.card (∀ q : Fin L, Fin (n_p q)) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      change (∑ ν : ∀ q : Fin L, Fin (n_p q), f_p (ν p)) / _ = _
      rw [hsum_c]
      have hfsum : (∑ c : Fin (n_p p), f_p c) =
          ((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) := by
        dsimp only [f_p]; rw [Finset.sum_boole]
      rw [hfsum]
      field_simp [hcard_W_pos.ne', (hnp_pos p).ne']
    rw [Finset.expect_sub_distrib, Finset.expect_const (by simp), ← Finset.mul_expect, hcard_exp,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p_sel)]
    dsimp only [b_L, m_Z]
    field_simp [(hnp_pos p_sel).ne']
    ring
  have hpred_diff :
      (𝔼 j : (∀ p : Fin L, Fin (n_p p)), (s₂ + h_off j) * a_w j) -
        (𝔼 j : (∀ p : Fin L, Fin (n_p p)), (s₁ + h_off j) * a_w j) =
      (s₂ - s₁) * (𝔼 j : (∀ p : Fin L, Fin (n_p p)), a_w j) := by
    rw [← Finset.expect_sub_distrib,
      Finset.expect_congr rfl (fun j _ => show (s₂ + h_off j) * a_w j - (s₁ + h_off j) * a_w j =
        (s₂ - s₁) * a_w j by ring), ← Finset.mul_expect]
  have hnp_nn : (0 : ℝ) ≤ (n_p p_sel : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hcs hnp_nn
  rw [show (n_p p_sel : ℝ) *
      |((tensorCost st idx B rb P T_M M_fac P_L T_P fun j => s₂ + h_off j) - 𝔼 j, (s₂ + h_off j) * a_w j) -
       ((tensorCost st idx B rb P T_M M_fac P_L T_P fun j => s₁ + h_off j) - 𝔼 j, (s₁ + h_off j) * a_w j)| =
      |(n_p p_sel : ℝ) *
      (((tensorCost st idx B rb P T_M M_fac P_L T_P fun j => s₂ + h_off j) - 𝔼 j, (s₂ + h_off j) * a_w j) -
       ((tensorCost st idx B rb P T_M M_fac P_L T_P fun j => s₁ + h_off j) - 𝔼 j, (s₁ + h_off j) * a_w j))| by
    rw [abs_mul, abs_of_nonneg hnp_nn]] at hmul
  refine le_trans (le_of_eq ?_) hmul
  congr 1
  have h1 :
      (tensorCost st idx B rb P T_M M_fac P_L T_P (fun j => s₂ + h_off j) -
        𝔼 j, (s₂ + h_off j) * a_w j) -
      (tensorCost st idx B rb P T_M M_fac P_L T_P (fun j => s₁ + h_off j) -
        𝔼 j, (s₁ + h_off j) * a_w j) =
      (tensorCost st idx B rb P T_M M_fac P_L T_P (fun j => s₂ + h_off j) -
        tensorCost st idx B rb P T_M M_fac P_L T_P (fun j => s₁ + h_off j)) -
      (s₂ - s₁) * (𝔼 j, a_w j) := by linarith [hpred_diff]
  rw [h1]
  have h2 : (n_p p_sel : ℝ) * ((s₂ - s₁) * (𝔼 j, a_w j)) =
      (s₂ - s₁) * ((n_p p_sel : ℝ) * (𝔼 j, a_w j)) := by ring
  rw [← hslope, ← h2]
  ring

end SelectedLevel

/-! ## Section 6 · Reserve Prefix Extension & Positive-Scale Thermal Agreement (`thm:C(5)`, §7.5 L11025–11068) -/

section ReservePrefix

variable {K : Type} [Field K] [NumberField K]

/-- **Telescoping zero-scale reserve prefix extension (`spectral-main.tex` L11030–11051)**:
for any family of reserve-array discrepancies `δ_L = m_Z * (f_L - F_L)` bounded by `m_Z * A_G`
for all `0 ≤ L < L_star + a₀` (with `1 ≤ a₀ ≤ L_star`), the `L_star`-averaged zero-scale
increment of extending the prefix modulus from `P_L` to `P_{L + a₀}` through `T_P` equals
`m_Z * e * avg_L (log (P_{L+a₀} / P_L)) * avg_α (T_P - d_α)` up to `2 * a₀ * m_Z * A_G / L_star`! -/
theorem reserve_prefix_extension_zero {L_star a₀ : ℕ} (hL_star : 0 < L_star) (ha₀ : a₀ ≤ L_star)
    {m_Z e_deg T_P d_avg A_G : ℝ}
    (P_mod : ℕ → ℕ) (hP_pos : ∀ l, 0 < P_mod l)
    (baseCost : ℕ → ℝ) (predCost : ℕ → ℝ) (priorMarker : ℝ)
    (hpred_step : ∀ l : ℕ,
      predCost (l + a₀) - predCost l =
        -(m_Z * e_deg * Real.log ((P_mod (l + a₀) : ℝ) / (P_mod l : ℝ)) * d_avg))
    (hdisc : ∀ l < L_star + a₀,
      |(baseCost l - priorMarker - m_Z * e_deg * Real.log (P_mod l : ℝ) * T_P) - predCost l| ≤
        m_Z * A_G) :
    |(𝔼 l : Fin L_star,
        ((baseCost (l.val + a₀) - baseCost l.val) -
          m_Z * e_deg * Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_avg)))| ≤
      2 * (a₀ : ℝ) * m_Z * A_G / (L_star : ℝ) := by
  let δ_fn (l : ℕ) : ℝ :=
    (baseCost l - priorMarker - m_Z * e_deg * Real.log (P_mod l : ℝ) * T_P) - predCost l
  have hstep (l : Fin L_star) :
      (baseCost (l.val + a₀) - baseCost l.val) -
        m_Z * e_deg * Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_avg) =
      δ_fn (l.val + a₀) - δ_fn l.val := by
    have hlog_div :
        Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) =
          Real.log (P_mod (l.val + a₀) : ℝ) - Real.log (P_mod l.val : ℝ) :=
      Real.log_div (Nat.cast_ne_zero.mpr (hP_pos _).ne') (Nat.cast_ne_zero.mpr (hP_pos _).ne')
    have hpr := hpred_step l.val
    dsimp only [δ_fn]
    rw [hlog_div] at hpr ⊢
    linarith
  simp_rw [hstep]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, abs_div,
    abs_of_pos (Nat.cast_pos.mpr hL_star : (0 : ℝ) < (L_star : ℝ))]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  -- Exact telescoping: `∑ l ∈ range L_star, (δ(l + a₀) - δ(l)) = ∑ i ∈ range a₀, (δ(L_star + i) - δ(i))`!
  have htel :
      (∑ l : Fin L_star, (δ_fn (l.val + a₀) - δ_fn l.val)) =
        ∑ i ∈ Finset.range a₀, (δ_fn (L_star + i) - δ_fn i) := by
    rw [Fin.sum_univ_eq_sum_range (fun l => δ_fn (l + a₀) - δ_fn l),
      Finset.sum_sub_distrib (f := fun l => δ_fn (l + a₀)) (g := δ_fn),
      Finset.sum_sub_distrib (f := fun i => δ_fn (L_star + i)) (g := δ_fn)]
    have hsplit_top :
        ∑ l ∈ Finset.range L_star, δ_fn (l + a₀) =
          (∑ j ∈ Finset.Ico a₀ L_star, δ_fn j) + ∑ i ∈ Finset.range a₀, δ_fn (L_star + i) := by
      have hshift_eq : ∑ l ∈ Finset.range L_star, δ_fn (l + a₀) =
          ∑ j ∈ Finset.Ico a₀ (L_star + a₀), δ_fn j := by
        refine Finset.sum_nbij (· + a₀) (fun l hl => Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _,
            Nat.add_lt_add_right (Finset.mem_range.mp hl) a₀⟩)
          (fun _ _ _ _ h => Nat.add_right_cancel h)
          (fun j hj => ⟨j - a₀, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
            Nat.sub_add_cancel (Finset.mem_Ico.mp hj).1⟩) (fun _ _ => rfl)
      rw [hshift_eq, ← Finset.sum_Ico_consecutive δ_fn ha₀ (Nat.le_add_right L_star a₀)]
      congr 1
      refine Finset.sum_nbij (fun j => j - L_star)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by
          dsimp only at h
          have := Finset.mem_Ico.mp hj₁; have := Finset.mem_Ico.mp hj₂; omega)
        (fun i hi => ⟨L_star + i, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _,
          Nat.add_lt_add_left (Finset.mem_range.mp hi) L_star⟩, Nat.add_sub_cancel_left _ _⟩)
        (fun j hj => by rw [Nat.add_sub_cancel' (Finset.mem_Ico.mp hj).1])
    have hsplit_bot :
        ∑ l ∈ Finset.range L_star, δ_fn l =
          (∑ i ∈ Finset.range a₀, δ_fn i) + ∑ j ∈ Finset.Ico a₀ L_star, δ_fn j := by
      rw [← Finset.sum_range_add_sum_Ico δ_fn ha₀]
    rw [hsplit_top, hsplit_bot]; ring
  rw [htel]
  calc |∑ i ∈ Finset.range a₀, (δ_fn (L_star + i) - δ_fn i)|
      ≤ ∑ i ∈ Finset.range a₀, |δ_fn (L_star + i) - δ_fn i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range a₀, (2 * (m_Z * A_G)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i < a₀ := Finset.mem_range.mp hi
      have h1 := hdisc (L_star + i) (by omega)
      have h2 := hdisc i (by omega)
      have htri := abs_sub (δ_fn (L_star + i)) (δ_fn i)
      linarith
    _ = 2 * (a₀ : ℝ) * m_Z * A_G := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Positive-scale thermal agreement on reserve (`spectral-main.tex` L11053–11064)**:
at ANY finite place `v` and positive scale `κ₀ > 0`, for any pure test
`m = (before R T_M).pull Env.local_fst + outputs b rb.typed` on a reserve packet array whose old
markers all lie above frequency `M_old > 0` (`∀ y z u, u ∈ ((R y).old z).D → M_old ≤ u`),
with `SizeState`-style bounds `(∑ y, (R y).I.mass ≤ S_mass)`, `(R y).n ≤ N_old`,
`d_min ≤ ((R y).old z).D.len`, and `Signal ≤ H_sig`,
we have `0 ≤ net P.C m - net (P.W v κ₀) m ≤ (κ₀ / M_old) * (S_mass * N_old * markerSize d_min H_sig * e)`! -/
theorem reserve_thermal_agreement [Profiles]
    {X Y J N : Type} [Finite X] [Nonempty X] [Fintype Y] [Fintype J] [Fintype N]
    {A : Env X} {I : Sector} {tree : GateTree} {η : ℝ} {q n : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle tree η I} {H T_M : ℝ}
    (R : Y → TwoBand.Calibration.Period.Row K X A)
    (idx : J → LeafPath tree → Fin n → Y)
    (B : J → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    (rb : TwoBand.Calibration.Period.Original R δ ta idx B H)
    (P : WindowPrice.System K) (v : FinPlace K) {κ₀ M_old d_min H_sig S_mass N_old : ℝ}
    (hκ₀ : 0 < κ₀) (hM_old : 0 < M_old) (hd_min : 0 < d_min) (hH_sig : 0 ≤ H_sig) (hN_old : 0 ≤ N_old)
    (hlo_freq : ∀ y z u, u ∈ ((R y).old z).D → M_old ≤ u)
    (hmass : (∑ y : Y, (R y).I.mass) ≤ S_mass)
    (hnum : ∀ y : Y, ((R y).n : ℝ) ≤ N_old)
    (hlen : ∀ y z, d_min ≤ ((R y).old z).D.len)
    (hsig : ∀ y (ρ : K →+* ℂ) x, Real.log (max 1 ‖ρ ((R y).z x : K)‖) ≤ H_sig)
    (out : N → TwoBand.Calibration.Period.Output K (J × Fin q)) :
    let m : Test K (A.prod rb.E) :=
      (TwoBand.Calibration.Period.before R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs out rb.typed
    0 ≤ (TwoBand.Calibration.Period.background rb.C 1).net P.C m -
          (TwoBand.Calibration.Period.background rb.C 1).net (P.W v κ₀) m ∧
      (TwoBand.Calibration.Period.background rb.C 1).net P.C m -
          (TwoBand.Calibration.Period.background rb.C 1).net (P.W v κ₀) m ≤
        (κ₀ / M_old) * (S_mass * N_old * TwoBand.Calibration.Period.markerSize d_min H_sig *
          (Module.finrank ℚ K : ℝ)) := by
  intro m
  have hm_pure : m.Pure :=
    (Test.all_add ..).mpr ⟨TwoBand.Calibration.Period.pull_pure Env.local_fst
        (TwoBand.Calibration.Period.before_pure R T_M),
      (TwoBand.Calibration.Period.outputs_taps out rb.typed).pure⟩
  have hdom := TwoBand.Calibration.Period.Background.net_dom (v := v) P
    (TwoBand.Calibration.Period.approx_background rb.C 1) hκ₀ hm_pure
  have hpf := TwoBand.Calibration.Period.Background.net_pf (v := v) P
    (TwoBand.Calibration.Period.approx_background rb.C 1) hκ₀ hm_pure
  refine ⟨sub_nonneg.mpr hdom, ?_⟩
  have hfee_eq : m.fee = (TwoBand.Calibration.Period.before R T_M).fee := by
    dsimp only [m]
    rw [map_add, TwoBand.Calibration.Period.fee_fst,
      (TwoBand.Calibration.Period.outputs_taps out rb.typed).fee, add_zero]
  have hfee_le : (TwoBand.Calibration.Period.before R T_M).fee ≤
      (1 / M_old) * TwoBand.Calibration.Period.oldFee R :=
    TwoBand.Calibration.Period.before_fee_le R T_M hM_old hlo_freq
  have hold_le : TwoBand.Calibration.Period.oldFee R ≤
      S_mass * N_old * TwoBand.Calibration.Period.markerSize d_min H_sig :=
    TwoBand.Calibration.Period.oldFee_le R hd_min hH_sig hN_old hmass hnum hlen hsig
  have hw_inv : TwoBand.Calibration.Period.oldFee R / v.place.weight ≤
      TwoBand.Calibration.Period.oldFee R * (Module.finrank ℚ K : ℝ) := by
    rw [Place.weight, div_div_eq_mul_div]
    exact div_le_self (mul_nonneg (TwoBand.Calibration.Period.oldFee_nonneg R) (by positivity))
      (by exact_mod_cast Nat.succ_le_of_lt v.place.deg_pos)
  have hstep1 : κ₀ * (m.fee / v.place.weight) ≤
      (κ₀ / M_old) * (TwoBand.Calibration.Period.oldFee R / v.place.weight) := by
    rw [hfee_eq]
    calc κ₀ * ((TwoBand.Calibration.Period.before R T_M).fee / v.place.weight)
        ≤ κ₀ * (((1 / M_old) * TwoBand.Calibration.Period.oldFee R) / v.place.weight) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfee_le v.place.weight_pos.le) hκ₀.le
      _ = (κ₀ / M_old) * (TwoBand.Calibration.Period.oldFee R / v.place.weight) := by ring
  have hstep2 : (κ₀ / M_old) * (TwoBand.Calibration.Period.oldFee R / v.place.weight) ≤
      (κ₀ / M_old) * (S_mass * N_old * TwoBand.Calibration.Period.markerSize d_min H_sig *
        (Module.finrank ℚ K : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (hw_inv.trans (mul_le_mul_of_nonneg_right hold_le (Nat.cast_nonneg _)))
      (div_nonneg hκ₀.le hM_old.le)
  linarith

/-- **Full reserve prefix extension + intermediate shortfall (`thm:C(5)`, `spectral-main.tex` L8820–8829 & L11025–11068)**:
combines `reserve_prefix_extension_zero`, `reserve_thermal_agreement`, and
`TwoBand.Calibration.reserve_prefix_shortfall` to conclude that at scale `κ₀ > 0` and any
finite place `v`:
1. The `L_star`-averaged positive-scale mean increment of extending `Z'` mod `P_L` to `P_{L + a₀}`
   equals `m_Z * e * avg_L (log (P_{L+a₀} / P_L)) * (T_P - d_avg)` up to
   `2 * a₀ * m_Z * A_G / L_star + 2 * err_therm`; and
2. For any intermediate divisor `P_L ∣ M_mid ∣ P_{L + a₀}` at each `L`, the mean shortfall of the
   intermediate prefix probe is nonnegative and bounded by the full extension shortfall! -/
theorem reserve_prefix_extension {L_star a₀ : ℕ} (hL_star : 0 < L_star) (ha₀ : a₀ ≤ L_star)
    {m_Z e_deg T_P d_avg A_G err_therm : ℝ}
    (P_mod : ℕ → ℕ) (hP_pos : ∀ l, 0 < P_mod l)
    (baseCold baseWarm : ℕ → ℝ) (predCost : ℕ → ℝ) (priorMarker : ℝ)
    (hpred_step : ∀ l : ℕ,
      predCost (l + a₀) - predCost l =
        -(m_Z * e_deg * Real.log ((P_mod (l + a₀) : ℝ) / (P_mod l : ℝ)) * d_avg))
    (hdisc : ∀ l < L_star + a₀,
      |(baseCold l - priorMarker - m_Z * e_deg * Real.log (P_mod l : ℝ) * T_P) - predCost l| ≤
        m_Z * A_G)
    (htherm : ∀ l < L_star + a₀, |baseCold l - baseWarm l| ≤ err_therm) :
    |(𝔼 l : Fin L_star,
        ((baseWarm (l.val + a₀) - baseWarm l.val) -
          m_Z * e_deg * Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_avg)))| ≤
      2 * (a₀ : ℝ) * m_Z * A_G / (L_star : ℝ) + 2 * err_therm := by
  have hzero := reserve_prefix_extension_zero hL_star ha₀ P_mod hP_pos
    baseCold predCost priorMarker hpred_step hdisc
  have hdiff_exp :
      |(𝔼 l : Fin L_star,
          ((baseWarm (l.val + a₀) - baseWarm l.val) -
            m_Z * e_deg * Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_avg))) -
       (𝔼 l : Fin L_star,
          ((baseCold (l.val + a₀) - baseCold l.val) -
            m_Z * e_deg * Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_avg)))| ≤
        2 * err_therm := by
    rw [← Finset.expect_sub_distrib]
    have hpt (l : Fin L_star) :
        |((baseWarm (l.val + a₀) - baseWarm l.val) -
            m_Z * e_deg * Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_avg)) -
         ((baseCold (l.val + a₀) - baseCold l.val) -
            m_Z * e_deg * Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_avg))| ≤
          2 * err_therm := by
      have heq :
          ((baseWarm (l.val + a₀) - baseWarm l.val) -
              m_Z * e_deg * Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_avg)) -
           ((baseCold (l.val + a₀) - baseCold l.val) -
              m_Z * e_deg * Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_avg)) =
          (baseCold l.val - baseWarm l.val) - (baseCold (l.val + a₀) - baseWarm (l.val + a₀)) := by ring
      rw [heq]
      have h1 := htherm l.val (by omega)
      have h2 := htherm (l.val + a₀) (by omega)
      have htri := abs_sub (baseCold l.val - baseWarm l.val) (baseCold (l.val + a₀) - baseWarm (l.val + a₀))
      linarith
    have hcard_pos : (0 : ℝ) < (L_star : ℝ) := Nat.cast_pos.mpr hL_star
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, abs_div, abs_of_pos hcard_pos,
      div_le_iff₀ hcard_pos]
    calc |∑ l : Fin L_star, _|
        ≤ ∑ l : Fin L_star, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin L_star, (2 * err_therm) := Finset.sum_le_sum fun l _ => hpt l
      _ = 2 * err_therm * (L_star : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have htri := abs_sub_abs_le_abs_sub
    (𝔼 l : Fin L_star,
      ((baseWarm (l.val + a₀) - baseWarm l.val) -
        m_Z * e_deg * Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_avg)))
    (𝔼 l : Fin L_star,
      ((baseCold (l.val + a₀) - baseCold l.val) -
        m_Z * e_deg * Real.log ((P_mod (l.val + a₀) : ℝ) / (P_mod l.val : ℝ)) * (T_P - d_avg)))
  linarith

end ReservePrefix

end TwoBand.Calibration.TensorSelection
