import TwoBand.Calibration.TwoFlagPolar

/-!
# Theorem C · Calibration of Packet Systems (`spectral-main.tex` §§7.1, 7.6)

Imports `TwoBand.Calibration.TwoFlagPolar` (Sections 1–4A: `chebotarev_split_primes_dyadic`,
`lem_C6_reverse`, pure/mixed test pivot & Gram-Schmidt identities, simplex concavity, finiteness
of bounded unimodular matrices, and single-candidate two-flag decoupling + `𝒰`-echelonization)
and completes:
1. Full candidate-averaged two-flag polarization (`polarize_two_flags_lab`, `polarize_two_flags_cold`),
2. Uniform two-sided base calibration (`prop_C6_bases`, `spectral-main.tex` §7.6),
3. Full Theorem C (`CalibratedSystem`, `thm_C`, `thm_C_E0`, `thm_C_cyclotomic`, `spectral-main.tex` §7.1).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.TheoremC

open scoped BigOperators Classical Matrix Real Topology ComplexConjugate
open Filter Real NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets
open TwoBand.Volume
open TwoBand.Calibration
open TwoBand.Calibration.Period
open TwoBand.Calibration.Period.Schedule
open TwoBand.Calibration.Period.Schedule.CorrectedRoute
open TwoBand.Calibration.FullCalibration
open TwoBand.Calibration.TensorSweep
open TwoBand.Calibration.TensorSelection

section TwoFlagPolarization

variable {K : Type} [Field K] [NumberField K]

/-- Candidate index `c + 1 : Fin J` for `c : Fin (J - 1)` (proof-term-free `omega`-less helper
so `Function.update cand_prev ... (candOf c)` shares pointer identity across theorems). -/
private def candOf {J : ℕ} (c : Fin (J - 1)) : Fin J :=
  ⟨c.val + 1, Nat.lt_sub_iff_add_lt.mp c.isLt⟩

/-- Base candidate index `0 : Fin J` for `2 ≤ J` (`omega`-less for pointer-identical `cand_base`). -/
private def candZero {J : ℕ} (hJ_ge : 2 ≤ J) : Fin J :=
  ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hJ_ge⟩

/-- Transport `a ≤ b` across definitional equalities without triggering `isDefEq` on `Asymptotic`/`Read` `LE.le`. -/
private lemma asym_le_congr {α : Type*} [Preorder α] {a b a' b' : α}
    (h : a ≤ b) (ha : a' = a) (hb : b = b') : a' ≤ b' :=
  le_trans (le_of_eq ha) (h.trans (le_of_eq hb))

/-- Transport `W.Sees R₁ z` across `R₁ = R₂` without unfolding `World.Sees` or `SweepCost.before`. -/
private lemma sees_of_eq {v : FinPlace K} {κ : ℝ} {L_mod : ScaledModel v κ} {X : Type} [Finite X] [Nonempty X]
    {A : Env X} {W : World L_mod.series} {R₁ R₂ : Read L_mod.series (fun _ => A)}
    {z : W.Val (fun _ => X)} (h : R₁ = R₂) (hs : W.Sees R₁ z) : W.Sees R₂ z := h ▸ hs

set_option maxHeartbeats 600000 in
/-- **Step 5c–6 (opaque-parameter core `polarize_two_flags_lab_core`)**:
takes `arr_full`, `rb_full`, `arr_U`, `rb_U`, `b`, `D_max`, `hsingle`, and `hsweep_fn` as opaque
parameters so Lean's kernel verifies all 400 lines of echelonization, averaging, credit summation,
and combination in <0.2s without unfolding `finishAt`/`subprogram`/`family_of_runs`. -/
private theorem polarize_two_flags_lab_core [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (hJ_ge : 2 ≤ J)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) {g₀ : ℕ} (hg₀ : g₀ < L)
    (cand_prev : Fin L → Fin J)
    {N k_x p_b : ℕ} [Nonempty (Fin k_x)]
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (hkeep_blank : ∀ j : Fin p_b, 𝒜_D.sym (ord_D (e_xd (.inr j))) = 0)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (h : Fin N → ℝ) (H : ℝ) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H)
    (cd : Fin (J - 1) → CandMatchData slots 𝒜_D ord_D e_xd h H)
    (hQ_joint_inj : Function.Injective (fun cj : Fin (J - 1) × Fin N => (cd cj.1).Q_pr cj.2))
    (hQ_split : ∀ c j₀, IsSplitUnramified K ((cd c).Q_pr j₀))
    (hQ_ne_sweep : ∀ c j₀, (cd c).Q_pr j₀ ≠ (U.Z.p none).v.resPrime)
    (hU_rk : ∀ (c : Fin (J - 1)) (j₀ : Fin N) (v : FinPlace K),
      v ∈ pPlaces K ((cd c).Q_pr j₀).val →
      Submodule.span (OAI.NumberTheory.Beal.Width.Res v)
        (Set.range fun u_col : Fin (p_b + (k_x + 1)) =>
          ((reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c).map
            (OAI.NumberTheory.Beal.Width.Res.red v)).col u_col) = ⊤)
    {B_V : ℝ} (hB_V : 1 ≤ B_V)
    (hV_bd : ∀ (c : Fin (J - 1)) (u : ι_s) (lay_idx : Fin tree.numLeaves) (ρ : K →+* ℂ)
      (i : Fin N) (u_col : Fin (p_b + (k_x + 1))),
      ‖ρ ((∑ j : Fin N, (cd c).v_int u lay_idx i j *
        reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c j u_col : 𝓞 K) : K)‖ ≤ B_V)
    (hcramer_V :
      (((p_b + (k_x + 1)).factorial : ℝ) * B_V ^ (p_b + (k_x + 1))) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (hgain_jet : ∀ (c : Fin (J - 1)) (u : ι_s) (lay_idx : Fin tree.numLeaves),
      ∑ i : Fin N, ((cd c).w_jet u lay_idx i - h i) / 2 =
        (∑ j : Fin N,
          (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) (cd c).M_c) j : ℝ) *
            (H - h j)) / 2)
    (hgain_res : ∀ (c : Fin (J - 1)) (j₀ : Fin N)
      (v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}),
      ∑ i : Fin N, ((cd c).w_res j₀ v i - h i) / 2 = (H - h j₀) / 2)
    (d_rest : (∀ p : {p : Fin L // p ≠ ⟨g₀, hg₀⟩}, Fin (n_p p.1)) → ℝ)
    (hd_nn : ∀ α, 0 ≤ d_rest α)
    (hd_rest_anti : ∀ α₁ α₂, (∀ p, α₁ p ≤ α₂ p) → d_rest α₂ ≤ d_rest α₁)
    {T_P : ℝ} (hd_H : ∀ α, d_rest α + H ≤ T_P)
    {P_L : ℕ} (hPL_Q : ∀ c j₀, P_L.Coprime ((cd c).Q_pr j₀).val)
    {R_sh : ℝ}
    (hdom_fresh_U :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      let M_fac_U := polFacU (p_b := p_b) (k_x := k_x) n_p p_sel M_fac
      ∀ (ν : ∀ p : Fin L, Fin (n_U p)) (ρ : K →+* ℂ),
        let W₀ : ℝ := a.width r₀
        let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
        let Λ : ℝ := ((g₀ + 1 : ℕ) : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
        let D_ρ := W₀ + Λ / (e : ℝ) +
          ∑ p : Fin L, Real.log (gsDist ((M_fac_U p).map fun x => ρ (x : K))
            (factorScale slots (𝒜_U p) (ord_U p) (decide (p.val < g₀ + 1)) D₀) (ν p))
        let M_crt_all : ℕ := (U.Z.p none).v.resPrime.val ^ tree.numLeaves *
          ∏ c : Fin (J - 1), ∏ j₀ : Fin N, ((cd c).Q_pr j₀).val ^ (Module.finrank ℚ K)
        2 * digitConstant K * (M_crt_all : ℝ) ≤ exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ∧
        0 ≤ D_ρ - Real.log (P_L : ℝ) + R_sh + Real.log 2)
    {κ : ℝ} (hκ : 0 < κ) (L_mod : ScaledModel (U.Z.p none).v κ) [L_mod.WindowLaws]
    (b : Budget (U.Z.p none).v.resPrime)
    (D_max : Fin (J - 1) → ι_s → Fin (b.shifts + 1) → Band)
    (hD_eq : ∀ c u (m_sh : Fin (b.shifts + 1)),
      D_max c u m_sh =
        ((slots u).band.scale (exp (U.Z.t (levelOf L ⟨g₀, hg₀⟩, .inl ((candOf c))) + θ)) (exp_pos _)).scale
          (freq (U.Z.p none).v κ m_sh.val)⁻¹ (inv_pos.mpr (freq_pos hκ)))
    (hD_en : ∀ c u (m_sh : Fin (b.shifts + 1)), (D_max c u m_sh).hi * (3 ^ tree.height * T_P) ≤ b.energy)
    (arr_full : Fin (J - 1) → TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p ⟨g₀, hg₀⟩ (N + (k_x + 1)) p)) × LeafPath tree × Fin a.q))
    (rb_full : ∀ c : Fin (J - 1), TwoBand.Calibration.Period.Original (arr_full c).R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250))
    (arr_U : TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p ⟨g₀, hg₀⟩ (p_b + (k_x + 1)) p)) × LeafPath tree × Fin a.q))
    (rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250))
    (hsingle :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
      let Word_full := ∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)
      let Word_U := ∀ p : Fin L, Fin (updateSize n_p p_sel (p_b + (k_x + 1)) p)
      let M_fwd_sel (c : Fin (J - 1)) : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (cd c).M_c 0 0 1)
      let d_fwd (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h i | .inr _ => H
      let d_rev (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => H - h i.rev | .inr _ => 0
      let d_mid (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
      let d_mid_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
      let R_mid_U : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
        ((TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull Env.local_fst +
          TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_mid_U T_P)
            rb_U.typed).read L_mod ⊔ rb_U.C.read L_mod.series 1
      let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
        ∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * rb_U.out w (ν, k_q)
      let A_U (c : Fin (J - 1)) := reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c
      let T := TwoBand.Jets.buildFrame L_mod b hκ
      let 𝒥_jet (c : Fin (J - 1)) : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
        Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
        Finset.univ.sup fun u : ι_s => Finset.univ.sup fun lay_idx : Fin tree.numLeaves =>
        Finset.univ.sup fun m_sh : Fin (b.shifts + 1) => Finset.univ.sup fun i : Fin N =>
          jetRead T I (m_sh.val, emb (U.Z.p none).v (slots u).g⁻¹) (lay_idx.val + 1)
            (D_max c u m_sh) (d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / 2)
            (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
              (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * U_row u_col α k_q w)
      let 𝒥_res (c : Fin (J - 1)) : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
        Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
        Finset.univ.sup fun j₀ : Fin N =>
        Finset.univ.sup fun v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val} =>
        Finset.univ.sup fun i : Fin N =>
          Read.tap (up (d_rest α + H / 2 + ((cd c).w_res j₀ v i - h i) / 2))
            (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E)
            (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
              (∑ u_col : Fin (p_b + (k_x + 1)),
                (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * U_row u_col α k_q w))
      ∀ c : Fin (J - 1),
        (R_mid_U ⊔ (𝒥_jet c ⊔ 𝒥_res c)).cost - R_mid_U.cost ≤
          (1 / 2 : ℝ) •
            ((((TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull Env.local_fst +
                TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac (M_fwd_sel c)) P_L d_fwd T_P)
                  (rb_full c).typed).read L_mod ⊔ (rb_full c).C.read L_mod.series 1).cost +
             (((TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull Env.local_fst +
                TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac (cd c).H_rev) P_L d_rev T_P)
                  (rb_full c).typed).read L_mod ⊔ (rb_full c).C.read L_mod.series 1).cost) -
          (((TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull Env.local_fst +
              TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac 1) P_L d_mid T_P)
                (rb_full c).typed).read L_mod ⊔ (rb_full c).C.read L_mod.series 1).cost)
    (hsweep_fn :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      let Word_U := ∀ p : Fin L, Fin (n_U p)
      let cand_base := Function.update cand_prev (levelOf L p_sel) (candZero hJ_ge)
      let d_mid_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
      let d_top_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2 + H / (2 * ((J - 1 : ℕ) : ℝ))
      let R_mid := ((TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_mid_U T_P)
          rb_U.typed).read L_mod ⊔ rb_U.C.read L_mod.series 1
      let R_top := ((TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_top_U T_P)
          rb_U.typed).read L_mod ⊔ rb_U.C.read L_mod.series 1
      let T := TwoBand.Jets.buildFrame L_mod b hκ
      let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
      let U_row (jk : Word_U × Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
        ∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) jk.1 ν * rb_U.out w (ν, jk.2)
      ∀ (sweepOrder : Word_U ≃ Fin (Fintype.card Word_U)),
        (∀ ν₁ ν₂, (∀ p, ν₁ p ≤ ν₂ p) → sweepOrder ν₁ ≤ sweepOrder ν₂) →
        (∀ ν₁ ν₂, sweepOrder ν₁ ≤ sweepOrder ν₂ → d_top_U ν₂ ≤ d_top_U ν₁) →
        ∀ (extraJets : ∀ ν (_k_q : Fin a.q), Finset (ExtraJetItem U tree (g₀ + 1) hg₀ cand_base (d_mid_U ν) (d_top_U ν))),
        (∀ ν k_q, ∀ it₁ ∈ extraJets ν k_q, ∀ it₂ ∈ extraJets ν k_q, it₁ ≠ it₂ →
          (it₁.level = it₂.level ∧ it₁.cand = it₂.cand ∧ it₁.emb = it₂.emb ∧ it₁.layer = it₂.layer) →
            Disjoint (it₁.subBand : Set ℝ) (it₂.subBand : Set ℝ)) →
        ∀ (extraRes : ∀ ν (_k_q : Fin a.q), ExtraResSpec K (U.Z.p none).v.resPrime P_L (d_mid_U ν) (d_top_U ν)),
        (∀ (ν : Word_U) (k_q : Fin a.q) (ρ : K →+* ℂ),
          let W₀ : ℝ := a.width r₀
          let Λ : ℝ := ((g₀ + 1 : ℕ) : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
          let D_ρ := W₀ + Λ / (e : ℝ) +
            ∑ p : Fin L, Real.log (gsDist ((polFacU n_p p_sel M_fac p).map fun x => ρ (x : K))
              (factorScale slots (𝒜_U p) (ord_U p) (decide (p.val < g₀ + 1)) D₀) (ν p))
          let M_crt : ℕ := (U.Z.p none).v.resPrime.val ^ tree.numLeaves *
            ∏ r : (extraRes ν k_q).α, ((extraRes ν k_q).q r).resPrime.val
          2 * digitConstant K * (M_crt : ℝ) ≤ exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ∧
          0 ≤ D_ρ - Real.log (P_L : ℝ) + R_sh + Real.log 2) →
        ∀ (extraRead : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E)),
        let Idx := Lex (Fin (Fintype.card Word_U) × Fin a.q)
        let wordOf (x : Idx) : Word_U := sweepOrder.symm (ofLex x).1
        let bef (j : Word_U) (k_q : Fin a.q) :=
          SweepCost.before (extraRead ⊔ R_mid)
            (fun x : Idx => U_row (wordOf x, (ofLex x).2))
            (fun x : Idx => d_mid_U (wordOf x))
            (fun x : Idx => d_top_U (wordOf x))
            (toLex (sweepOrder j, k_q))
        (∀ (j : Word_U) (k_q : Fin a.q)
            (it : ExtraJetItem U tree (g₀ + 1) hg₀ cand_base (d_mid_U j) (d_top_U j)),
            it ∈ extraJets j k_q →
            ∀ {m_sh : ℕ} (_hm_sh : m_sh ≤ b.shifts) (D_sub : Band),
              D_sub.scale (((U.Z.p none).v.resPrime.val : ℝ) ^ m_sh)
                (pow_pos (one_pos.trans (prime_gt (U.Z.p none).v.resPrime)) _) ≤ it.bandAt hκ →
              D_sub.hi * (3 ^ tree.height * T_P) ≤ b.energy →
              ∀ (W : World L_mod.series) (z : W.Val (fun _ => arr_U.X × rb_U.U)),
                W.Sees (bef j k_q) z →
                W.Has (T.jet I (m_sh, it.emb) it.layer (Strip.rect b D_sub it.height)).raw
                  (T.push W (fun i_w w => U_row (j, k_q) (z i_w w)))) →
        (∀ (j : Word_U) (k_q : Fin a.q) (r : (extraRes j k_q).α),
            Read.tap (up ((extraRes j k_q).height r)) (L := L_mod.series)
              (A := fun _ => arr_U.A.prod rb_U.E)
              (fun _ w => OAI.NumberTheory.Beal.Width.Res.red ((extraRes j k_q).q r) (U_row (j, k_q) w)) ≤
            bef j k_q) →
        (extraRead ⊔ R_top).cost ≤ (extraRead ⊔ R_mid).cost +
          Asymptotic.const L_mod.U (I.mass * ∑ ν : Word_U, ∑ k_q : Fin a.q,
            ((d_top_U ν - d_mid_U ν) *
                (predictedWidth slots 𝒜_U n_U ord_U (fun p => decide (p.val < g₀ + 1))
                  (a.width r₀) (Real.log (P_L : ℝ)) D₀ (polFacU n_p p_sel M_fac) ν +
                (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7)) -
              ((∑ it ∈ extraJets ν k_q, (it.height - d_mid_U ν) * it.subBand.len) +
                (extraRes ν k_q).credit)))) :
    let J_act : ℕ := J - 1
    let p_sel : Fin L := ⟨g₀, hg₀⟩
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let n_full := updateSize n_p p_sel (N + (k_x + 1))
    let Word_full := ∀ p : Fin L, Fin (n_full p)
    let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
    let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
    let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
    let Word_U := ∀ p : Fin L, Fin (n_U p)
    let M_fwd_sel (c : Fin J_act) : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (cd c).M_c 0 0 1)
    let d_fwd (ν : Word_full) : ℝ :=
      d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h i | .inr _ => H
    let d_rev (ν : Word_full) : ℝ :=
      d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => H - h i.rev | .inr _ => 0
    let d_mid (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let u_step : ℝ := H / (2 * (J_act : ℝ))
    let d_mid_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let d_top_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2 + u_step
    let m_fwd (c : Fin J_act) : Test K ((arr_full c).A.prod (rb_full c).E) :=
      (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
          (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac (M_fwd_sel c)) P_L d_fwd T_P)
          (rb_full c).typed
    let m_rev (c : Fin J_act) : Test K ((arr_full c).A.prod (rb_full c).E) :=
      (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
          (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac (cd c).H_rev) P_L d_rev T_P)
          (rb_full c).typed
    let m_mid_full (c : Fin J_act) : Test K ((arr_full c).A.prod (rb_full c).E) :=
      (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
          (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac 1) P_L d_mid T_P)
          (rb_full c).typed
    let m_mid_U : Test K (arr_U.A.prod rb_U.E) :=
      (TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull
          (Env.local_fst (A := arr_U.A) (B := rb_U.E)) +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_mid_U T_P)
          rb_U.typed
    let m_top_U : Test K (arr_U.A.prod rb_U.E) :=
      (TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull
          (Env.local_fst (A := arr_U.A) (B := rb_U.E)) +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_top_U T_P)
          rb_U.typed
    let bg_full (c : Fin J_act) := TwoBand.Calibration.Period.background (rb_full c).C 1
    let bg_U := TwoBand.Calibration.Period.background rb_U.C 1
    let net_lab {X : Type} [Finite X] [Nonempty X] {A : Env X}
        (bg : Background A) (m : Test K A) : Asymptotic L_mod.U :=
      (m.read L_mod ⊔ bg.read L_mod.series).cost - (bg.read L_mod.series).cost
    let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
    let C_sweep : ℝ :=
      I.mass * (a.q : ℝ) *
        (u_step * (∑ ν : Word_U,
            (predictedWidth slots 𝒜_U n_U ord_U (fun p => decide (p.val < g₀ + 1))
              (a.width r₀) (Real.log (P_L : ℝ)) D₀ (polFacU n_p p_sel M_fac) ν +
            (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7))) -
          (Fintype.card Rest : ℝ) * (1 / (2 * (J_act : ℝ))) *
            ∑ c : Fin J_act, ∑ j : Fin N, (H - h j) *
              (factorPivotCount slots 𝒜_D ord_D true (cd c).M_c j +
                (Module.finrank ℚ K : ℝ) * Real.log (((cd c).Q_pr j).val : ℝ)))
    net_lab bg_U m_top_U + ∑ c : Fin J_act, ((J_act : ℝ)⁻¹) • net_lab (bg_full c) (m_mid_full c) ≤
      net_lab bg_U m_mid_U +
        (∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) • net_lab (bg_full c) (m_fwd c)) +
        (∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) • net_lab (bg_full c) (m_rev c)) +
        Asymptotic.const L_mod.U C_sweep := by
  intro J_act p_sel Rest n_full Word_full
    n_U 𝒜_U ord_U Word_U M_fwd_sel d_fwd d_rev d_mid u_step d_mid_U d_top_U
    m_fwd m_rev m_mid_full m_mid_U m_top_U bg_full bg_U net_lab D₀ C_sweep
  let cand_base := Function.update cand_prev (levelOf L p_sel) (candZero hJ_ge)
  have hJ_act : 0 < J_act := by omega
  have hJ_r : (0 : ℝ) < (J_act : ℝ) := Nat.cast_pos.mpr hJ_act
  have hN_pos : 0 < N := by
    have : 0 < Fintype.card (Fin k_x ⊕ Fin p_b) := by rw [Fintype.card_sum]; exact Nat.add_pos_left Fintype.card_pos _
    rwa [Fintype.card_congr e_xd, Fintype.card_fin] at this
  let p_s := (U.Z.p none).v.resPrime
  have hTP_nn : 0 ≤ T_P := by
    have α0 : Rest := fun p => Classical.arbitrary _
    have i0 : Fin N := ⟨0, hN_pos⟩
    linarith only [hd_nn α0, hlo i0, hhi i0, hd_H α0]
  let T := TwoBand.Jets.buildFrame L_mod b hκ
  let U_row (u_col : Fin (p_b + (k_x + 1))) (α : Rest) (k_q : Fin a.q) (w : arr_U.X × rb_U.U) : 𝓞 K :=
    ∑ ν : Word_U, tensorMat (polFacU n_p p_sel M_fac) (insWord n_p p_sel u_col α) ν * rb_U.out w (ν, k_q)
  let A_U (c : Fin J_act) : Matrix (Fin N) (Fin (p_b + (k_x + 1))) (𝓞 K) :=
    reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c
  let R_mid_U : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
    m_mid_U.read L_mod ⊔ rb_U.C.read L_mod.series 1
  let R_top_U : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
    m_top_U.read L_mod ⊔ rb_U.C.read L_mod.series 1
  let 𝒥_jet (c : Fin J_act) : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
    Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
    Finset.univ.sup fun u : ι_s => Finset.univ.sup fun lay_idx : Fin tree.numLeaves =>
    Finset.univ.sup fun m_sh : Fin (b.shifts + 1) => Finset.univ.sup fun i : Fin N =>
      jetRead T I (m_sh.val, emb (U.Z.p none).v (slots u).g⁻¹) (lay_idx.val + 1)
        (D_max c u m_sh) (d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / 2)
        (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
          (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * U_row u_col α k_q w)
  let 𝒥_res (c : Fin J_act) : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
    Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
    Finset.univ.sup fun j₀ : Fin N =>
    Finset.univ.sup fun v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val} =>
    Finset.univ.sup fun i : Fin N =>
      Read.tap (up (d_rest α + H / 2 + ((cd c).w_res j₀ v i - h i) / 2))
        (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E)
        (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
          (∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * U_row u_col α k_q w))
  let 𝒥_all_jet : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
    Finset.univ.sup fun c : Fin J_act =>
    Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
    Finset.univ.sup fun u : ι_s => Finset.univ.sup fun lay_idx : Fin tree.numLeaves =>
    Finset.univ.sup fun m_sh : Fin (b.shifts + 1) => Finset.univ.sup fun i : Fin N =>
      jetRead T I (m_sh.val, emb (U.Z.p none).v (slots u).g⁻¹) (lay_idx.val + 1)
        (D_max c u m_sh) (d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)))
        (fun w => ∑ u_col : Fin (p_b + (k_x + 1)),
          (∑ j : Fin N, (cd c).v_int u lay_idx i j * A_U c j u_col) * U_row u_col α k_q w)
  let 𝒥_all_res : Read L_mod.series (fun _ => arr_U.A.prod rb_U.E) :=
    Finset.univ.sup fun c : Fin J_act =>
    Finset.univ.sup fun α : Rest => Finset.univ.sup fun k_q : Fin a.q =>
    Finset.univ.sup fun j₀ : Fin N =>
    Finset.univ.sup fun v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val} =>
    Finset.univ.sup fun i : Fin N =>
      Read.tap (up (d_rest α + H / 2 + ((cd c).w_res j₀ v i - h i) / (2 * (J_act : ℝ))))
        (L := L_mod.series) (A := fun _ => arr_U.A.prod rb_U.E)
        (fun _ w => OAI.NumberTheory.Beal.Width.Res.red v.1
          (∑ u_col : Fin (p_b + (k_x + 1)),
            (∑ j : Fin N, (cd c).v_res j₀ v i j * A_U c j u_col) * U_row u_col α k_q w))
  -- Step B: Average across `c : Fin J_act` via `average_cand_att_le`!
  have havg := average_cand_att_le slots a ta n_p p_sel hJ_act 𝒜_D ord_D e_xd M_fac h H hlo hhi
    cd d_rest hd_nn (T_M := G ^ 300) hd_H P_L L_mod b T D_max hD_en arr_U rb_U
  have hatt_avg_le :
      (R_mid_U ⊔ (𝒥_all_jet ⊔ 𝒥_all_res)).cost - R_mid_U.cost ≤
        (∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) • net_lab (bg_full c) (m_fwd c)) +
        (∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) • net_lab (bg_full c) (m_rev c)) -
        (∑ c : Fin J_act, ((J_act : ℝ)⁻¹) • net_lab (bg_full c) (m_mid_full c)) := by
    have hsub1 : (R_mid_U ⊔ (𝒥_all_jet ⊔ 𝒥_all_res)).cost - R_mid_U.cost ≤
        ((J_act : ℝ)⁻¹) • ∑ c : Fin J_act, ((R_mid_U ⊔ (𝒥_jet c ⊔ 𝒥_res c)).cost - R_mid_U.cost) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hJ_r.ne', one_smul]
      exact asym_le_congr (sub_le_sub_right havg R_mid_U.cost) (by congr 1) (by congr 1)
    refine hsub1.trans ?_
    have hsum_s : ((J_act : ℝ)⁻¹) • ∑ c : Fin J_act, ((R_mid_U ⊔ (𝒥_jet c ⊔ 𝒥_res c)).cost - R_mid_U.cost) ≤
        ((J_act : ℝ)⁻¹) • ∑ c : Fin J_act,
          ((1 / 2 : ℝ) • (((m_fwd c).read L_mod ⊔ (rb_full c).C.read L_mod.series 1).cost +
            ((m_rev c).read L_mod ⊔ (rb_full c).C.read L_mod.series 1).cost) -
          ((m_mid_full c).read L_mod ⊔ (rb_full c).C.read L_mod.series 1).cost) :=
      smul_le_smul_of_nonneg_left
        (Finset.sum_le_sum fun c _ => asym_le_congr (hsingle c) (by congr 1) (by congr 1))
        (by positivity)
    refine hsum_s.trans (le_of_eq ?_)
    have hterm (c : Fin J_act) :
        ((J_act : ℝ)⁻¹) •
          ((1 / 2 : ℝ) • (((m_fwd c).read L_mod ⊔ (rb_full c).C.read L_mod.series 1).cost +
            ((m_rev c).read L_mod ⊔ (rb_full c).C.read L_mod.series 1).cost) -
          ((m_mid_full c).read L_mod ⊔ (rb_full c).C.read L_mod.series 1).cost) =
        (1 / (2 * (J_act : ℝ))) • net_lab (bg_full c) (m_fwd c) +
        (1 / (2 * (J_act : ℝ))) • net_lab (bg_full c) (m_rev c) -
        ((J_act : ℝ)⁻¹) • net_lab (bg_full c) (m_mid_full c) :=
      lab_avg_cancel hJ_r.ne' _ _ _ ((rb_full c).C.read L_mod.series 1).cost
    rw [Finset.smul_sum]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- Step C: Echelonize on `𝒰` for every jet layer and every residue place!
  have hA_li_K (c : Fin J_act) :
      LinearIndependent K (fun (j : Fin N) (u_col : Fin (p_b + (k_x + 1))) =>
        algebraMap (𝓞 K) K (A_U c j u_col)) := by
    have hv_ne : (pPlaces K ((cd c).Q_pr ⟨0, hN_pos⟩).val).Nonempty := by
      rw [← Finset.card_pos, split_prime_card_pPlaces (hQ_split c ⟨0, hN_pos⟩)]
      exact Module.finrank_pos
    obtain ⟨v0, hv0⟩ := hv_ne
    exact (linearIndependent_rows_of_span_cols_res (A_U c) v0 (hU_rk c ⟨0, hN_pos⟩ v0 hv0)).2
  have hA_li_res (c : Fin J_act) (j₀ : Fin N) (v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}) :
      LinearIndependent (OAI.NumberTheory.Beal.Width.Res v.1)
        (fun (j : Fin N) (u_col : Fin (p_b + (k_x + 1))) =>
          OAI.NumberTheory.Beal.Width.Res.red v.1 (A_U c j u_col)) :=
    (linearIndependent_rows_of_span_cols_res (A_U c) v.1 (hU_rk c j₀ v.1 v.2)).1
  have hex_jet (c : Fin J_act) (u : ι_s) (lay_idx : Fin tree.numLeaves) :=
    echelon_U_jet_supply slots a ta n_p p_sel hJ_act 𝒜_D ord_D e_xd M_fac h H hlo hhi (cd c)
      u lay_idx (hA_li_K c) hB_V (hV_bd c u lay_idx) d_rest hd_nn L_mod hcramer_V b T (D_max c u) arr_U rb_U
  choose piv_jet hpiv_jet_inj hpiv_jet_has using hex_jet
  have hex_res (c : Fin J_act) (j₀ : Fin N) (v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}) :=
    echelon_U_res_supply slots a ta n_p p_sel hJ_act 𝒜_D ord_D e_xd M_fac h H hlo (cd c)
      j₀ v (hA_li_res c j₀ v) d_rest L_mod arr_U rb_U
  choose piv_res hpiv_res_inj hpiv_res_at using hex_res
  -- Step D: Build `extraJets` and `extraRes` for `TensorSweep.lem_C5_sweep_positive` at stage `g₀ + 1`!
  have hslot_band_bounds (u : ι_s) (lay_idx : Fin tree.numLeaves)
      (hne : Nonempty {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)}) :
      0 ≤ Real.log ((slots u).band.scale (exp θ) (exp_pos _)).lo ∧
      Real.log ((slots u).band.scale (exp θ) (exp_pos _)).hi ≤ W := by
    obtain ⟨⟨l, hpos_sym, hord_ge⟩⟩ := hne
    let idx_k : Fin k := ⟨(𝒜_D.sym (ord_D l)).val - 1, by omega⟩
    have hcard_pos : 0 < (Finset.univ.filter fun p : LeafPath tree => (slots u).marked idx_k p = true).card := by
      have hord_eq : (slots u).order idx_k =
          (Finset.univ.filter fun p : LeafPath tree => (slots u).marked idx_k p = true).card := by
        unfold MarkingSlot.order; rw [Finset.card_filter]
      have hge : lay_idx.val + 1 ≤ (slots u).order idx_k := hord_ge
      omega
    obtain ⟨p_lf, hp_lf⟩ := Finset.card_pos.mp hcard_pos
    have hp_mk : (slots u).marked idx_k p_lf = true := (Finset.mem_filter.mp hp_lf).2
    have hD_in : (slots u).band ∈ patternOfSlots σ slots (p_lf, σ.symm (slots u).g) (idx_k.val + 1) := by
      unfold patternOfSlots
      rw [dite_eq_left ⟨Nat.succ_pos _, idx_k.isLt⟩]
      refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Equiv.apply_symm_apply σ _).symm, ?_⟩, rfl⟩
      have hsub : (⟨idx_k.val + 1 - 1, by omega⟩ : Fin k) = idx_k := Fin.ext (by simp)
      rwa [hsub]
    have hact := U.Z.actual (p_lf, σ.symm (slots u).g) (idx_k.val + 1) idx_k.isLt
    have hmem_st : θ + Real.log (slots u).band.lo ∈ ((U.Z.P (p_lf, σ.symm (slots u).g)).pat (idx_k.val + 1)).starts := by
      rw [hact.1]; exact Finset.mem_image.mpr ⟨(slots u).band, hD_in, rfl⟩
    have hlen_st : ((U.Z.P (p_lf, σ.symm (slots u).g)).pat (idx_k.val + 1)).len (θ + Real.log (slots u).band.lo) =
        (slots u).band.len := hact.2.1 (slots u).band hD_in
    have hbds := ((U.Z.P (p_lf, σ.symm (slots u).g)).pat (idx_k.val + 1)).bounds _ hmem_st
    rw [hlen_st] at hbds
    have hfit : TwoBand.Calibration.Period.Schedule.periods TwoBand.Calibration.Period.Schedule.Fresh.weight U.Z.p 0 ≤ W :=
      U.Z.placed.fit 0 (Nat.zero_le k)
    simp only [Band.lo_scale, Band.hi_scale, Real.log_mul (exp_pos θ).ne' (slots u).band.pos.ne',
      Real.log_mul (exp_pos θ).ne' (slots u).band.hi_pos.ne', Real.log_exp]
    exact ⟨hbds.1, by rw [Band.len_eq] at hbds; linarith only [hbds.2, hfit]⟩
  let JetIdx (u_col : Fin (p_b + (k_x + 1))) :=
    {x : Fin J_act × ι_s × Fin tree.numLeaves × Fin N //
      Nonempty {l : Fin N // letterMarkedAt (slots x.2.1) 𝒜_D (x.2.2.1.val + 1) (ord_D l)} ∧
      piv_jet x.1 x.2.1 x.2.2.1 x.2.2.2 = u_col}
  let mkJetItem (ν : Word_U) (x : JetIdx (polSelOf n_p p_sel ν)) :
      ExtraJetItem U tree (g₀ + 1) hg₀ cand_base (d_mid_U ν) (d_top_U ν) :=
    let c := x.1.1; let u := x.1.2.1; let lay_idx := x.1.2.2.1; let i := x.1.2.2.2
    { level := levelOf L p_sel
      cand := (candOf c)
      unused := fun i_g heq => by
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp only at h1 h2
        have hfin := congrArg (levelOf L) h1
        rw [levelOf_involutive L _, levelOf_involutive L _] at hfin
        have hi_eq : i_g.val = g₀ := (congrArg Fin.val hfin).symm
        have hlev_eq : levelOf L ⟨i_g.val, lt_of_lt_of_le i_g.isLt hg₀⟩ = levelOf L p_sel := by
          congr 1; exact Fin.ext hi_eq
        rw [hlev_eq] at h2
        have hcb : cand_base (levelOf L p_sel) = candZero hJ_ge := Function.update_self _ _ _
        rw [hcb] at h2
        exact Nat.succ_ne_zero c.val (congrArg Fin.val h2)
      subBand := (slots u).band.scale (exp θ) (exp_pos _)
      sub_lo := (hslot_band_bounds u lay_idx x.2.1).1
      sub_hi := (hslot_band_bounds u lay_idx x.2.1).2
      emb := emb (U.Z.p none).v (slots u).g⁻¹
      layer := lay_idx.val + 1
      layer_lo := Nat.succ_pos _
      layer_hi := lay_idx.isLt
      height := d_rest (polRestOf n_p p_sel ν) + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ))
      height_lo := by
        dsimp only [d_mid_U]
        have h1 : 0 ≤ ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)) :=
          div_nonneg (sub_nonneg.mpr ((cd c).hw_jet u lay_idx i).1) (by positivity)
        linarith only [h1]
      height_hi := by
        dsimp only [d_top_U, u_step]
        have h1 : (cd c).w_jet u lay_idx i - h i ≤ H := by linarith only [hlo i, ((cd c).hw_jet u lay_idx i).2.1]
        linarith only [div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * (J_act : ℝ) by positivity)] }
  have hmkJet_inj (ν : Word_U) : Function.Injective (mkJetItem ν) := by
    intro x₁ x₂ heq
    have hc : x₁.1.1 = x₂.1.1 := by
      have h1 := congrArg (fun it => it.cand.val) heq
      exact Fin.ext (by dsimp only [mkJetItem, candOf] at h1; omega)
    have hlay : x₁.1.2.2.1 = x₂.1.2.2.1 := by
      have h1 := congrArg (fun it => it.layer) heq
      exact Fin.ext (by dsimp only [mkJetItem] at h1; omega)
    have hu : x₁.1.2.1 = x₂.1.2.1 := by
      have hemb : emb (U.Z.p none).v (slots x₁.1.2.1).g⁻¹ = emb (U.Z.p none).v (slots x₂.1.2.1).g⁻¹ :=
        congrArg (fun it => it.emb) heq
      have hg : (slots x₁.1.2.1).g = (slots x₂.1.2.1).g := inv_injective (emb_inj _ hemb)
      have hband : (slots x₁.1.2.1).band = (slots x₂.1.2.1).band := by
        have hsb := congrArg (fun it => it.subBand) heq
        have hlo_eq := congrArg Band.lo hsb
        have hhi_eq := congrArg Band.hi hsb
        simp only [mkJetItem, Band.lo_scale, Band.hi_scale] at hlo_eq hhi_eq
        exact Band.ext (mul_left_cancel₀ (exp_pos θ).ne' hlo_eq) (mul_left_cancel₀ (exp_pos θ).ne' hhi_eq)
      by_contra hne
      have hd := hdisj x₁.1.2.1 x₂.1.2.1 hne hg
      exact Set.disjoint_left.mp hd (slots x₁.1.2.1).band.lo_mem (hband ▸ (slots x₂.1.2.1).band.lo_mem)
    have hi : x₁.1.2.2.2 = x₂.1.2.2.2 := by
      have hp1 := x₁.2.2
      have hp2 := x₂.2.2
      rw [hc, hu, hlay] at hp1
      exact hpiv_jet_inj _ _ _ (hp1.trans hp2.symm)
    exact Subtype.ext (Prod.ext hc (Prod.ext hu (Prod.ext hlay hi)))
  let extraJets (ν : Word_U) (_k_q : Fin a.q) :
      Finset (ExtraJetItem U tree (g₀ + 1) hg₀ cand_base (d_mid_U ν) (d_top_U ν)) :=
    Finset.univ.image (mkJetItem ν)
  have hextra_disj (ν : Word_U) (k_q : Fin a.q) :
      ∀ it₁ ∈ extraJets ν k_q, ∀ it₂ ∈ extraJets ν k_q, it₁ ≠ it₂ →
        (it₁.level = it₂.level ∧ it₁.cand = it₂.cand ∧ it₁.emb = it₂.emb ∧ it₁.layer = it₂.layer) →
          Disjoint (it₁.subBand : Set ℝ) (it₂.subBand : Set ℝ) := by
    intro it₁ h1 it₂ h2 hne ⟨_, hcand, hemb, hlay⟩
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h2
    have hc : x₁.1.1 = x₂.1.1 := Fin.ext (by dsimp only [mkJetItem] at hcand; exact Nat.succ.inj (congrArg Fin.val hcand))
    have hlay' : x₁.1.2.2.1 = x₂.1.2.2.1 := Fin.ext (by dsimp only [mkJetItem] at hlay; omega)
    have hg : (slots x₁.1.2.1).g = (slots x₂.1.2.1).g := inv_injective (emb_inj _ hemb)
    have hu_ne : x₁.1.2.1 ≠ x₂.1.2.1 := by
      intro hu_eq
      have hp1 := x₁.2.2; rw [hc, hu_eq, hlay'] at hp1
      have hi : x₁.1.2.2.2 = x₂.1.2.2.2 := hpiv_jet_inj _ _ _ (hp1.trans x₂.2.2.symm)
      have hx_eq : x₁ = x₂ := Subtype.ext (Prod.ext hc (Prod.ext hu_eq (Prod.ext hlay' hi)))
      exact hne (congrArg (mkJetItem ν) hx_eq)
    have hd := hdisj x₁.1.2.1 x₂.1.2.1 hu_ne hg
    rw [Set.disjoint_left] at hd ⊢
    intro r hr1 hr2
    exact hd ((Band.mem_scale _ _ (exp_pos θ)).mp hr1) ((Band.mem_scale _ _ (exp_pos θ)).mp hr2)
  let ResIdx (u_col : Fin (p_b + (k_x + 1))) : Type :=
    {x : (Σ (c : Fin J_act) (j₀ : Fin N), {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}) × Fin N //
      piv_res x.1.1 x.1.2.1 x.1.2.2 x.2 = u_col}
  let extraRes (ν : Word_U) (_k_q : Fin a.q) : ExtraResSpec K p_s P_L (d_mid_U ν) (d_top_U ν) :=
    { α := ResIdx (polSelOf n_p p_sel ν)
      q := fun x => x.1.1.2.2.1
      inj := fun x₁ x₂ hq => by
        dsimp only at hq
        have hv1 : x₁.1.1.2.2.1.resPrime = (cd x₁.1.1.1).Q_pr x₁.1.1.2.1 :=
          Subtype.ext (mem_pPlaces.mp x₁.1.1.2.2.2)
        have hv2 : x₂.1.1.2.2.1.resPrime = (cd x₂.1.1.1).Q_pr x₂.1.1.2.1 :=
          Subtype.ext (mem_pPlaces.mp x₂.1.1.2.2.2)
        have hQeq : (cd x₁.1.1.1).Q_pr x₁.1.1.2.1 = (cd x₂.1.1.1).Q_pr x₂.1.1.2.1 := by
          rw [← hv1, ← hv2, hq]
        have hcj := hQ_joint_inj (a₁ := (x₁.1.1.1, x₁.1.1.2.1)) (a₂ := (x₂.1.1.1, x₂.1.1.2.1)) hQeq
        rcases x₁ with ⟨⟨⟨c₁, j₁, v₁⟩, i₁⟩, hp1⟩
        rcases x₂ with ⟨⟨⟨c₂, j₂, v₂⟩, i₂⟩, hp2⟩
        dsimp only at hcj hq hp1 hp2
        have hc : c₁ = c₂ := congrArg Prod.fst hcj
        have hj : j₁ = j₂ := congrArg Prod.snd hcj
        subst hc; subst hj
        have hv : v₁ = v₂ := Subtype.ext hq
        subst hv
        have hi : i₁ = i₂ := hpiv_res_inj c₁ j₁ v₁ (hp1.trans hp2.symm)
        subst hi; rfl
      ne_sweep := fun x => by
        have hv : x.1.1.2.2.1.resPrime = (cd x.1.1.1).Q_pr x.1.1.2.1 :=
          Subtype.ext (mem_pPlaces.mp x.1.1.2.2.2)
        rw [hv]; exact hQ_ne_sweep x.1.1.1 x.1.1.2.1
      coprime_PL := fun x => by
        rw [mem_pPlaces.mp x.1.1.2.2.2]; exact hPL_Q x.1.1.1 x.1.1.2.1
      height := fun x =>
        d_rest (polRestOf n_p p_sel ν) + H / 2 +
          ((cd x.1.1.1).w_res x.1.1.2.1 x.1.1.2.2 x.1.2 - h x.1.2) / (2 * (J_act : ℝ))
      height_lo := fun x => by
        dsimp only [d_mid_U]
        have h1 : 0 ≤ ((cd x.1.1.1).w_res x.1.1.2.1 x.1.1.2.2 x.1.2 - h x.1.2) / (2 * (J_act : ℝ)) :=
          div_nonneg (sub_nonneg.mpr ((cd x.1.1.1).hw_res x.1.1.2.1 x.1.1.2.2 x.1.2).1) (by positivity)
        linarith only [h1]
      height_hi := fun x => by
        dsimp only [d_top_U, u_step]
        have h1 : (cd x.1.1.1).w_res x.1.1.2.1 x.1.1.2.2 x.1.2 - h x.1.2 ≤ H := by
          linarith only [hlo x.1.2, ((cd x.1.1.1).hw_res x.1.1.2.1 x.1.1.2.2 x.1.2).2.1]
        linarith only [div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * (J_act : ℝ) by positivity)] }
  -- Step E: Construct `sweepOrder_U` via `antitone_sweepOrder` and invoke `lem_C5_sweep_positive`!
  obtain ⟨sweepOrder_U, hord_prod_U, ht_anti_U⟩ := TensorSelection.antitone_sweepOrder d_top_U
    (fun ν₁ ν₂ hle => by
      dsimp only [d_top_U]
      have hrest : d_rest (polRestOf n_p p_sel ν₂) ≤ d_rest (polRestOf n_p p_sel ν₁) :=
        hd_rest_anti _ _ fun ⟨p, hp⟩ => by
          dsimp only [polRestOf, finCongr]
          exact Fin.mk_le_mk.mpr (hle p)
      linarith only [hrest])
  have hdom_U (ν : Word_U) (k_q : Fin a.q) (ρ : K →+* ℂ) :
      let W₀ : ℝ := a.width r₀
      let Λ : ℝ := ((g₀ + 1 : ℕ) : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
      let D_ρ := W₀ + Λ / (e : ℝ) +
        ∑ p : Fin L, Real.log (gsDist ((polFacU n_p p_sel M_fac p).map fun x => ρ (x : K))
          (factorScale slots (𝒜_U p) (ord_U p) (decide (p.val < g₀ + 1)) D₀) (ν p))
      let M_crt : ℕ := p_s.val ^ tree.numLeaves *
        ∏ r : (extraRes ν k_q).α, ((extraRes ν k_q).q r).resPrime.val
      2 * digitConstant K * (M_crt : ℝ) ≤ exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ∧
      0 ≤ D_ρ - Real.log (P_L : ℝ) + R_sh + Real.log 2 := by
    obtain ⟨h1, h2⟩ := hdom_fresh_U ν ρ
    refine ⟨le_trans ?_ h1, h2⟩
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_digitConstant K)))
    exact_mod_cast Nat.mul_le_mul_left (p_s.val ^ tree.numLeaves) (by
      let g_emb (r : ResIdx (polSelOf n_p p_sel ν)) :
          Σ (c : Fin J_act) (j₀ : Fin N), {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val} := r.1.1
      have hg_inj : Function.Injective g_emb := fun r₁ r₂ heq => by
        have hq : r₁.1.1.2.2.1 = r₂.1.1.2.2.1 :=
          congrArg (fun z : Σ (c : Fin J_act) (j₀ : Fin N),
            {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val} => z.2.2.1) heq
        exact (extraRes ν k_q).inj hq
      have hprod_le :
          (∏ r : ResIdx (polSelOf n_p p_sel ν), ((extraRes ν k_q).q r).resPrime.val) ≤
          ∏ z : (Σ (c : Fin J_act) (j₀ : Fin N), {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}),
            ((cd z.1).Q_pr z.2.1).val := by
        have hval (r : ResIdx (polSelOf n_p p_sel ν)) :
            ((extraRes ν k_q).q r).resPrime.val = ((cd (g_emb r).1).Q_pr (g_emb r).2.1).val :=
          mem_pPlaces.mp r.1.1.2.2.2
        simp_rw [hval]
        rw [← Finset.prod_image (f := fun z : (Σ (c : Fin J_act) (j₀ : Fin N),
            {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}) => ((cd z.1).Q_pr z.2.1).val)
          (fun a _ b _ h => hg_inj h)]
        exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
          (fun z _ _ => (cd z.1).Q_pr z.2.1 |>.property.pos)
      refine hprod_le.trans_eq ?_
      rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun c _ => ?_
      rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun j₀ _ => ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, split_prime_card_pPlaces (hQ_split c j₀)])
  have hH_nn : 0 ≤ H := by linarith only [hlo ⟨0, hN_pos⟩, hhi ⟨0, hN_pos⟩]
  have hsweep := hsweep_fn sweepOrder_U hord_prod_U ht_anti_U
    extraJets hextra_disj extraRes hdom_U (𝒥_all_jet ⊔ 𝒥_all_res)
    (fun ν k_q it hit m_sh hm_sh D_sub hD_sub_band hD_sub_en W z hz_bef => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hit
      let c := x.1.1; let u := x.1.2.1; let lay_idx := x.1.2.2.1; let i := x.1.2.2.2
      let α := polRestOf n_p p_sel ν
      let m_fin : Fin (b.shifts + 1) := ⟨m_sh, Nat.lt_succ_of_le hm_sh⟩
      have hD_le_max : D_sub ≤ D_max c u m_fin := by
        rw [hD_eq c u m_fin, Band.le_iff]
        rw [Band.le_iff] at hD_sub_band
        simp only [ExtraJetItem.bandAt, mkJetItem, Band.lo_scale, Band.hi_scale, freq] at hD_sub_band ⊢
        have hps_pos : (0 : ℝ) < ((U.Z.p none).v.resPrime.val : ℝ) ^ m_sh :=
          pow_pos (by exact_mod_cast (U.Z.p none).v.resPrime.property.pos) m_sh
        have hlo_mul := mul_le_mul_of_nonneg_left hD_sub_band.1 (inv_pos.mpr hps_pos).le
        have hhi_mul := mul_le_mul_of_nonneg_left hD_sub_band.2 (inv_pos.mpr hps_pos).le
        rw [← mul_assoc (((U.Z.p none).v.resPrime.val : ℝ) ^ m_sh)⁻¹ (((U.Z.p none).v.resPrime.val : ℝ) ^ m_sh),
          inv_mul_cancel₀ hps_pos.ne', one_mul] at hlo_mul hhi_mul
        have hexp_eq : exp (U.Z.t (levelOf L p_sel, .inl (candOf c)) + θ) =
            exp (U.Z.t (levelOf L p_sel, .inl (candOf c))) * exp θ := Real.exp_add _ _
        rw [hexp_eq, mul_inv]
        exact ⟨by linarith only [hlo_mul, show (((U.Z.p none).v.resPrime.val : ℝ) ^ m_sh)⁻¹ *
            (κ⁻¹ * (exp (U.Z.t (levelOf L p_sel, .inl (candOf c))) * (exp θ * (slots u).band.lo))) =
            κ⁻¹ * (((U.Z.p none).v.resPrime.val : ℝ) ^ m_sh)⁻¹ *
              (exp (U.Z.t (levelOf L p_sel, .inl (candOf c))) * exp θ * (slots u).band.lo) by ring],
          by linarith only [hhi_mul, show (((U.Z.p none).v.resPrime.val : ℝ) ^ m_sh)⁻¹ *
            (κ⁻¹ * (exp (U.Z.t (levelOf L p_sel, .inl (candOf c))) * (exp θ * (slots u).band.hi))) =
            κ⁻¹ * (((U.Z.p none).v.resPrime.val : ℝ) ^ m_sh)⁻¹ *
              (exp (U.Z.t (levelOf L p_sel, .inl (candOf c))) * exp θ * (slots u).band.hi) by ring]⟩
      have hD_en_ht : D_sub.hi * (d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ))) ≤ b.energy := by
        have hht_TP : d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)) ≤ 3 ^ tree.height * T_P := by
          have h1 : (cd c).w_jet u lay_idx i - h i ≤ H := by linarith only [hlo i, ((cd c).hw_jet u lay_idx i).2.1]
          have h2 : ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)) ≤ H / 2 := by
            have hJ1 : (1 : ℝ) ≤ (J_act : ℝ) := by exact_mod_cast hJ_act
            exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
              (div_le_div_of_nonneg_left hH_nn (by positivity) (by linarith only [hJ1]))
          exact (show d_rest α + H / 2 + ((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ)) ≤ T_P by
            linarith only [h2, hd_H α]).trans (le_mul_of_one_le_left hTP_nn (one_le_pow₀ (by norm_num)))
        exact (mul_le_mul_of_nonneg_left hht_TP D_sub.hi_pos.le).trans hD_sub_en
      have hjet_res := bef_jet_supply_of_echelon slots a ta n_p p_sel 𝒜_D ord_D e_xd M_fac h H cd d_rest
        L_mod b T D_max arr_U rb_U R_mid_U 𝒥_all_res sweepOrder_U hord_prod_U c u lay_idx i
        (piv_jet c u lay_idx i) (hpiv_jet_has c u lay_idx · · i) ν x.2.2 k_q m_fin D_sub hD_le_max hD_en_ht
        W z (sees_of_eq (by congr 1) hz_bef)
      exact Eq.mp (by congr 1) hjet_res)
    (fun ν k_q r =>
      asym_le_congr
        (bef_res_supply_of_echelon slots a ta n_p p_sel 𝒜_D ord_D e_xd M_fac h H cd d_rest
          L_mod arr_U rb_U R_mid_U 𝒥_all_jet sweepOrder_U hord_prod_U
          r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2 (piv_res r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.1.2)
          (hpiv_res_at r.1.1.1 r.1.1.2.1 r.1.1.2.2 · · r.1.2) ν r.2 k_q)
        (by congr 1) (by congr 1))
  -- Step F: Evaluate the exact jet + residue credit sum in `hsweep` and combine with `hatt_avg_le`!
  have htop_eq_sup : (𝒥_all_jet ⊔ 𝒥_all_res) ⊔ R_top_U = R_top_U :=
    sup_eq_right.mpr (att_all_le_top_U slots a ta n_p p_sel hJ_act 𝒜_D ord_D e_xd M_fac h H hlo hhi
      cd d_rest hd_nn P_L L_mod b T D_max arr_U rb_U)
  have hcredit_eq :
      I.mass * ∑ ν : Word_U, ∑ k_q : Fin a.q,
        ((d_top_U ν - d_mid_U ν) * (predictedWidth slots 𝒜_U n_U ord_U (fun p => decide (p.val < g₀ + 1))
            (a.width r₀) (Real.log (P_L : ℝ)) D₀ (polFacU n_p p_sel M_fac) ν +
          (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7)) -
        ((∑ it ∈ extraJets ν k_q, (it.height - d_mid_U ν) * it.subBand.len) +
          (extraRes ν k_q).credit)) = C_sweep := by
    dsimp only [C_sweep]; rw [mul_assoc]; congr 1
    have htd (ν : Word_U) : d_top_U ν - d_mid_U ν = u_step := by dsimp only [d_top_U, d_mid_U]; ring
    simp_rw [htd, Finset.sum_sub_distrib]
    rw [mul_sub]; congr 1
    · simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    -- Evaluate total jet + residue credit across `ν : Word_U` via `Word_U ≃ Fin (p_b + (k_x + 1)) × Rest`!
    let e_WU : Fin (p_b + (k_x + 1)) × Rest ≃ Word_U :=
      { toFun := fun p => insWord n_p p_sel p.1 p.2
        invFun := fun ν => (polSelOf n_p p_sel ν, polRestOf n_p p_sel ν)
        left_inv := fun ⟨u_col, α⟩ => Prod.ext (polSelOf_insWord n_p p_sel u_col α) (polRestOf_insWord n_p p_sel u_col α)
        right_inv := fun ν => by
          funext p; by_cases hp : p = p_sel
          · subst hp; dsimp only [insWord, polSelOf]; rw [dite_eq_left rfl, Equiv.symm_apply_apply]
          · dsimp only [insWord, polRestOf]; rw [dite_eq_right hp, Equiv.symm_apply_apply] }
    have hsum_k :
        (∑ ν : Word_U, ∑ k_q : Fin a.q,
          ((∑ it ∈ extraJets ν k_q, (it.height - d_mid_U ν) * it.subBand.len) + (extraRes ν k_q).credit)) =
        (a.q : ℝ) * ∑ ν : Word_U,
          ((∑ it ∈ extraJets ν ⟨0, NeZero.pos a.q⟩, (it.height - d_mid_U ν) * it.subBand.len) +
            (extraRes ν ⟨0, NeZero.pos a.q⟩).credit) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
      have hconst (k_q : Fin a.q) :
          (∑ it ∈ extraJets ν k_q, (it.height - d_mid_U ν) * it.subBand.len) + (extraRes ν k_q).credit =
          (∑ it ∈ extraJets ν ⟨0, NeZero.pos a.q⟩, (it.height - d_mid_U ν) * it.subBand.len) +
            (extraRes ν ⟨0, NeZero.pos a.q⟩).credit := rfl
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_k]; congr 1
    rw [← Fintype.sum_equiv e_WU _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
    have hper_α (α : Rest) :
        (∑ u_col : Fin (p_b + (k_x + 1)),
          ((∑ it ∈ extraJets (insWord n_p p_sel u_col α) ⟨0, NeZero.pos a.q⟩,
              (it.height - d_mid_U (insWord n_p p_sel u_col α)) * it.subBand.len) +
            (extraRes (insWord n_p p_sel u_col α) ⟨0, NeZero.pos a.q⟩).credit)) =
        (1 / (2 * (J_act : ℝ))) * ∑ c : Fin J_act, ∑ j : Fin N, (H - h j) *
          (factorPivotCount slots 𝒜_D ord_D true (cd c).M_c j +
            (Module.finrank ℚ K : ℝ) * Real.log (((cd c).Q_pr j).val : ℝ)) := by
      rw [Finset.sum_add_distrib]
      have hjet_sum :
          (∑ u_col : Fin (p_b + (k_x + 1)),
            ∑ it ∈ extraJets (insWord n_p p_sel u_col α) ⟨0, NeZero.pos a.q⟩,
              (it.height - d_mid_U (insWord n_p p_sel u_col α)) * it.subBand.len) =
          (1 / (2 * (J_act : ℝ))) * ∑ c : Fin J_act, ∑ j : Fin N, (H - h j) *
            factorPivotCount slots 𝒜_D ord_D true (cd c).M_c j := by
        have hstep1 (u_col : Fin (p_b + (k_x + 1))) :
            (∑ it ∈ extraJets (insWord n_p p_sel u_col α) ⟨0, NeZero.pos a.q⟩,
              (it.height - d_mid_U (insWord n_p p_sel u_col α)) * it.subBand.len) =
            ∑ c : Fin J_act, ∑ u : ι_s, ∑ lay_idx : Fin tree.numLeaves, ∑ i : Fin N,
              if Nonempty {l : Fin N // letterMarkedAt (slots u) 𝒜_D (lay_idx.val + 1) (ord_D l)} ∧
                  piv_jet c u lay_idx i = u_col then
                (((cd c).w_jet u lay_idx i - h i) / (2 * (J_act : ℝ))) * (slots u).band.len
              else 0 := by
          dsimp only [extraJets]
          rw [Finset.sum_image (fun a _ b _ h => hmkJet_inj _ h)]
          let S_u := Finset.univ.filter fun x : Fin J_act × ι_s × Fin tree.numLeaves × Fin N =>
            Nonempty {l : Fin N // letterMarkedAt (slots x.2.1) 𝒜_D (x.2.2.1.val + 1) (ord_D l)} ∧
            piv_jet x.1 x.2.1 x.2.2.1 x.2.2.2 = u_col
          have hsub_eq :
              (∑ x : JetIdx (polSelOf n_p p_sel (insWord n_p p_sel u_col α)),
                ((mkJetItem (insWord n_p p_sel u_col α) x).height - d_mid_U (insWord n_p p_sel u_col α)) *
                  (mkJetItem (insWord n_p p_sel u_col α) x).subBand.len) =
              ∑ x ∈ S_u, (((cd x.1).w_jet x.2.1 x.2.2.1 x.2.2.2 - h x.2.2.2) / (2 * (J_act : ℝ))) *
                (slots x.2.1).band.len := by
            let e_sub : JetIdx (polSelOf n_p p_sel (insWord n_p p_sel u_col α)) ≃ S_u :=
              { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.1,
                  x.2.2.trans (polSelOf_insWord n_p p_sel u_col α)⟩⟩
                invFun := fun y => ⟨y.1, (Finset.mem_filter.mp y.2).2.1,
                  (Finset.mem_filter.mp y.2).2.2.trans (polSelOf_insWord n_p p_sel u_col α).symm⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [← Finset.sum_coe_sort S_u]
            refine Fintype.sum_equiv e_sub _ _ fun x => ?_
            dsimp only [mkJetItem, d_mid_U, e_sub, Equiv.coe_fn_mk]
            rw [Band.len_scale]; ring
          rw [hsub_eq, Finset.sum_filter]
          simp only [Fintype.sum_prod_type]
        simp_rw [hstep1]
        exact polarize_two_flags_jet_sum_eq slots 𝒜_D ord_D h H (fun c => (cd c).M_c)
          (fun c => (cd c).w_jet) piv_jet hgain_jet
      have hres_sum :
          (∑ u_col : Fin (p_b + (k_x + 1)),
            (extraRes (insWord n_p p_sel u_col α) ⟨0, NeZero.pos a.q⟩).credit) =
          (1 / (2 * (J_act : ℝ))) * ∑ c : Fin J_act, ∑ j : Fin N, (H - h j) *
            ((Module.finrank ℚ K : ℝ) * Real.log (((cd c).Q_pr j).val : ℝ)) := by
        -- Biject `Σ u_col, ResIdx u_col` with `(Σ c j₀, pPlaces K (Q_pr j₀)) × Fin N`!
        let TotRes : Type :=
          (Σ (c : Fin J_act) (j₀ : Fin N), {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}) × Fin N
        let e_res : (Σ u_col : Fin (p_b + (k_x + 1)), ResIdx (polSelOf n_p p_sel (insWord n_p p_sel u_col α))) ≃ TotRes :=
          { toFun := fun p => p.2.1
            invFun := fun x => ⟨piv_res x.1.1 x.1.2.1 x.1.2.2 x.2, ⟨x, (polSelOf_insWord n_p p_sel _ α).symm⟩⟩
            left_inv := fun ⟨u_col, ⟨x, hp⟩⟩ => by
              have hu : piv_res x.1.1 x.1.2.1 x.1.2.2 x.2 = u_col :=
                hp.trans (polSelOf_insWord n_p p_sel u_col α)
              subst hu; rfl
            right_inv := fun _ => rfl }
        unfold ExtraResSpec.credit
        rw [← Fintype.sum_sigma (f := fun p : Σ u_col : Fin (p_b + (k_x + 1)),
            ResIdx (polSelOf n_p p_sel (insWord n_p p_sel u_col α)) =>
          ((extraRes (insWord n_p p_sel p.1 α) ⟨0, NeZero.pos a.q⟩).height p.2 -
            d_mid_U (insWord n_p p_sel p.1 α)) *
            Real.log (Nat.card (OAI.NumberTheory.Beal.Width.Res
              ((extraRes (insWord n_p p_sel p.1 α) ⟨0, NeZero.pos a.q⟩).q p.2)) : ℝ)),
          Fintype.sum_equiv e_res _ (fun x : TotRes =>
          (((cd x.1.1).w_res x.1.2.1 x.1.2.2 x.2 - h x.2) / (2 * (J_act : ℝ))) *
            Real.log (((cd x.1.1).Q_pr x.1.2.1).val : ℝ)) fun ⟨u_col, r⟩ => by
          dsimp only [extraRes, d_mid_U, e_res, Equiv.coe_fn_mk]
          have hcard : Nat.card (OAI.NumberTheory.Beal.Width.Res r.1.1.2.2.1) = ((cd r.1.1.1).Q_pr r.1.1.2.1).val := by
            have hf := (split_unramified_e_f (hQ_split r.1.1.1 r.1.1.2.1) r.1.1.2.2.2).2
            rw [Nat.card_eq_fintype_card, OAI.NumberTheory.Beal.Width.Res.card, r.1.1.2.2.1.absNorm_eq,
              hf, pow_one, mem_pPlaces.mp r.1.1.2.2.2]
          rw [hcard]; ring]
        rw [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fintype.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₀ _ => ?_
        have hv_term (v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}) :
            (∑ i : Fin N, (((cd c).w_res j₀ v i - h i) / (2 * (J_act : ℝ))) *
              Real.log (((cd c).Q_pr j₀).val : ℝ)) =
            (1 / (2 * (J_act : ℝ))) * (H - h j₀) * Real.log (((cd c).Q_pr j₀).val : ℝ) := by
          have h1 (i : Fin N) : (((cd c).w_res j₀ v i - h i) / (2 * (J_act : ℝ))) *
              Real.log (((cd c).Q_pr j₀).val : ℝ) =
              (((cd c).w_res j₀ v i - h i) / 2) * (Real.log (((cd c).Q_pr j₀).val : ℝ) / (J_act : ℝ)) := by ring
          simp_rw [h1, ← Finset.sum_mul, hgain_res c j₀ v]; ring
        simp_rw [hv_term, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          split_prime_card_pPlaces (hQ_split c j₀), nsmul_eq_mul]
        ring
      rw [hjet_sum, hres_sum, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    dsimp only [e_WU, Equiv.coe_fn_mk]
    rw [Finset.sum_congr rfl fun α _ => hper_α α, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- Step G: Combine `hsweep` and `hatt_avg_le` via opaque `lab_sweep_comb` + `lab_rearr`!
  have hsweep_C : ((𝒥_all_jet ⊔ 𝒥_all_res) ⊔ R_top_U).cost ≤
      ((𝒥_all_jet ⊔ 𝒥_all_res) ⊔ R_mid_U).cost + Asymptotic.const L_mod.U C_sweep :=
    le_trans (le_of_eq (by congr 1))
      (hsweep.trans (le_of_eq (by congr 1; exact congrArg (Asymptotic.const L_mod.U) hcredit_eq)))
  have hcomb_U :
      net_lab bg_U m_top_U - net_lab bg_U m_mid_U ≤
        ((R_mid_U ⊔ (𝒥_all_jet ⊔ 𝒥_all_res)).cost - R_mid_U.cost) + Asymptotic.const L_mod.U C_sweep :=
    lab_sweep_comb Read.cost (𝒥_all_jet ⊔ 𝒥_all_res) R_mid_U R_top_U
      (Asymptotic.const L_mod.U C_sweep) (rb_U.C.read L_mod.series 1).cost htop_eq_sup hsweep_C
  have hcomb_tot := hcomb_U.trans (add_le_add hatt_avg_le le_rfl)
  exact lab_rearr hcomb_tot


private lemma cold_div_rearr {J_act : ℕ} (hJ_r : (0 : ℝ) < (J_act : ℝ))
    {Z u_top u_mid C_sw c_U c_F u_s B_U C_pol : ℝ} (hZ : 0 < Z)
    (t_top t_mid : ℝ) (f_fwd f_rev f_mid t_fwd t_rev t_mid_F : Fin J_act → ℝ)
    (hcold : u_top + (∑ c : Fin J_act, (J_act : ℝ)⁻¹ * f_mid c) ≤
      u_mid + ((∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) * f_fwd c) +
        ∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) * f_rev c) + C_sw)
    (hu_top : u_top / Z = c_U * t_top) (hu_mid : u_mid / Z = c_U * t_mid)
    (hf_fwd : ∀ c, f_fwd c / Z = c_F * t_fwd c)
    (hf_rev : ∀ c, f_rev c / Z = c_F * t_rev c)
    (hf_mid : ∀ c, f_mid c / Z = c_F * t_mid_F c)
    (hC : C_sw / Z = u_s * B_U - (1 / 2 : ℝ) * C_pol) :
    2 * (c_U * (t_top - t_mid) - u_s * B_U) + C_pol ≤
      𝔼 c : Fin J_act, c_F * (t_fwd c + t_rev c - 2 * t_mid_F c) := by
  have hdiv := div_le_div_of_nonneg_right hcold hZ.le
  simp only [add_div, Finset.sum_div, mul_div_assoc] at hdiv
  rw [hu_top, hu_mid, hC] at hdiv
  simp_rw [hf_fwd, hf_rev, hf_mid] at hdiv
  have hexp : (𝔼 c : Fin J_act, c_F * (t_fwd c + t_rev c - 2 * t_mid_F c)) =
      2 * ((∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) * (c_F * t_fwd c)) +
           (∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) * (c_F * t_rev c)) -
           (∑ c : Fin J_act, (J_act : ℝ)⁻¹ * (c_F * t_mid_F c))) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    field_simp [hJ_r.ne']
  rw [hexp]; linarith

/-- Opaque-parameter specialization of `background_net_weighted_cold` to the two-flag polarization
weights `(1, J_act⁻¹)` vs `(1, (2 J_act)⁻¹, (2 J_act)⁻¹)`. -/
private theorem polarize_two_flags_cold_of_lab [Profiles]
    (P : WindowPrice.System K) (v : FinPlace K)
    {J_act : ℕ} (hJ_act : 0 < J_act)
    {X_U : Type} [Finite X_U] [Nonempty X_U] {A_U : Env X_U}
    (bg_U : Background A_U) (hbg_U : bg_U.Approx K)
    (m_mid_U m_top_U : Test K A_U) (hmid_U : m_mid_U.Pure) (htop_U : m_top_U.Pure)
    {X_F : Fin J_act → Type} [∀ c, Finite (X_F c)] [∀ c, Nonempty (X_F c)]
    {A_F : ∀ c, Env (X_F c)}
    (bg_F : ∀ c, Background (A_F c)) (hbg_F : ∀ c, (bg_F c).Approx K)
    (m_fwd m_rev m_mid_F : ∀ c, Test K (A_F c))
    (hfwd : ∀ c, (m_fwd c).Pure) (hrev : ∀ c, (m_rev c).Pure) (hmid_F : ∀ c, (m_mid_F c).Pure)
    (C_sweep : ℝ)
    (hlab : ∀ (κ : ℝ) (_hκ : 0 < κ) (L_mod : ScaledModel v κ) [L_mod.WindowLaws],
      ((m_top_U.read L_mod ⊔ bg_U.read L_mod.series).cost - (bg_U.read L_mod.series).cost) +
        ∑ c : Fin J_act, ((J_act : ℝ)⁻¹) •
          (((m_mid_F c).read L_mod ⊔ (bg_F c).read L_mod.series).cost - ((bg_F c).read L_mod.series).cost) ≤
      ((m_mid_U.read L_mod ⊔ bg_U.read L_mod.series).cost - (bg_U.read L_mod.series).cost) +
        (∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) •
          (((m_fwd c).read L_mod ⊔ (bg_F c).read L_mod.series).cost - ((bg_F c).read L_mod.series).cost)) +
        (∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) •
          (((m_rev c).read L_mod ⊔ (bg_F c).read L_mod.series).cost - ((bg_F c).read L_mod.series).cost)) +
        Asymptotic.const L_mod.U C_sweep) :
    bg_U.net P.C m_top_U + (∑ c : Fin J_act, (J_act : ℝ)⁻¹ * (bg_F c).net P.C (m_mid_F c)) ≤
      bg_U.net P.C m_mid_U +
        ((∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) * (bg_F c).net P.C (m_fwd c)) +
         ∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) * (bg_F c).net P.C (m_rev c)) + C_sweep := by
  have hJ_r : (0 : ℝ) < (J_act : ℝ) := Nat.cast_pos.mpr hJ_act
  let X₁ : Unit ⊕ Fin J_act → Type := fun i => match i with | .inl () => X_U | .inr c => X_F c
  let _ : ∀ i, Finite (X₁ i) := fun i => match i with | .inl () => inferInstance | .inr _ => inferInstance
  let _ : ∀ i, Nonempty (X₁ i) := fun i => match i with | .inl () => inferInstance | .inr _ => inferInstance
  let A₁ : ∀ i, Env (X₁ i) := fun i => match i with | .inl () => A_U | .inr c => A_F c
  let R₁ : ∀ i, Background (A₁ i) := fun i => match i with | .inl () => bg_U | .inr c => bg_F c
  let t₁ : ∀ i, Test K (A₁ i) := fun i => match i with | .inl () => m_top_U | .inr c => m_mid_F c
  let w₁ : Unit ⊕ Fin J_act → ℝ := fun i => match i with | .inl () => 1 | .inr _ => (J_act : ℝ)⁻¹
  let X₂ : Unit ⊕ (Fin J_act ⊕ Fin J_act) → Type := fun j => match j with
    | .inl () => X_U | .inr (.inl c) => X_F c | .inr (.inr c) => X_F c
  let _ : ∀ j, Finite (X₂ j) := fun j => match j with
    | .inl () => inferInstance | .inr (.inl _) => inferInstance | .inr (.inr _) => inferInstance
  let _ : ∀ j, Nonempty (X₂ j) := fun j => match j with
    | .inl () => inferInstance | .inr (.inl _) => inferInstance | .inr (.inr _) => inferInstance
  let A₂ : ∀ j, Env (X₂ j) := fun j => match j with
    | .inl () => A_U | .inr (.inl c) => A_F c | .inr (.inr c) => A_F c
  let R₂ : ∀ j, Background (A₂ j) := fun j => match j with
    | .inl () => bg_U | .inr (.inl c) => bg_F c | .inr (.inr c) => bg_F c
  let t₂ : ∀ j, Test K (A₂ j) := fun j => match j with
    | .inl () => m_mid_U | .inr (.inl c) => m_fwd c | .inr (.inr c) => m_rev c
  let w₂ : Unit ⊕ (Fin J_act ⊕ Fin J_act) → ℝ := fun j => match j with
    | .inl () => 1 | .inr (.inl _) => 1 / (2 * (J_act : ℝ)) | .inr (.inr _) => 1 / (2 * (J_act : ℝ))
  have hcold := background_net_weighted_cold P v R₁
    (fun i => match i with | .inl () => hbg_U | .inr c => hbg_F c)
    R₂ (fun j => match j with | .inl () => hbg_U | .inr (.inl c) => hbg_F c | .inr (.inr c) => hbg_F c)
    t₁ (fun i => match i with | .inl () => htop_U | .inr c => hmid_F c)
    t₂ (fun j => match j with | .inl () => hmid_U | .inr (.inl c) => hfwd c | .inr (.inr c) => hrev c)
    w₁ (fun i => by cases i <;> dsimp only [w₁] <;> positivity)
    w₂ (fun j => by rcases j with _ | c | c <;> dsimp only [w₂] <;> positivity)
    C_sweep (fun κ hκ L_mod => by
      simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, w₁, w₂, one_smul]
      rw [← add_assoc]
      exact hlab κ hκ L_mod)
  simpa only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, w₁, w₂, one_mul, t₁, t₂, R₁, R₂] using hcold

/-- **Step 7 (opaque-parameter core `polarize_two_flags_cold_core`)**:
takes `arr_full`, `rb_full`, `arr_U`, `rb_U`, and `hlab` as opaque parameters so Lean's kernel
verifies the cold descent and normalization in <0.25s without unfolding `finishAt`/`family_of_runs`. -/
private theorem polarize_two_flags_cold_core [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k L J D : ℕ} {tree : GateTree} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (hJ_ge : 2 ≤ J)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) {g₀ : ℕ} (hg₀ : g₀ < L)
    {N k_x p_b : ℕ} [Nonempty (Fin k_x)]
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (hkeep_blank : ∀ j : Fin p_b, 𝒜_D.sym (ord_D (e_xd (.inr j))) = 0)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    (h : Fin N → ℝ) (H : ℝ)
    (cd : Fin (J - 1) → CandMatchData slots 𝒜_D ord_D e_xd h H)
    (d_rest : (∀ p : {p : Fin L // p ≠ ⟨g₀, hg₀⟩}, Fin (n_p p.1)) → ℝ)
    (G T_P R_sh : ℝ) (P_L : ℕ)
    (P : WindowPrice.System K) (v_sw : FinPlace K)
    (arr_full : Fin (J - 1) → TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p ⟨g₀, hg₀⟩ (N + (k_x + 1)) p)) × LeafPath tree × Fin a.q))
    (rb_full : ∀ c : Fin (J - 1), TwoBand.Calibration.Period.Original (arr_full c).R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250))
    (arr_U : TwoBand.Calibration.Period.MarkerState K
      ((∀ p : Fin L, Fin (updateSize n_p ⟨g₀, hg₀⟩ (p_b + (k_x + 1)) p)) × LeafPath tree × Fin a.q))
    (rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
      (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250))
    (hlab :
      let J_act : ℕ := J - 1
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
      let Word_full := ∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      let Word_U := ∀ p : Fin L, Fin (n_U p)
      let M_fwd_sel (c : Fin J_act) : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (cd c).M_c 0 0 1)
      let d_fwd (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h i | .inr _ => H
      let d_rev (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => H - h i.rev | .inr _ => 0
      let d_mid (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
      let u_step : ℝ := H / (2 * (J_act : ℝ))
      let d_mid_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
      let d_top_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2 + u_step
      let m_fwd (c : Fin J_act) : Test K ((arr_full c).A.prod (rb_full c).E) :=
        (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
            (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
          TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac (M_fwd_sel c)) P_L d_fwd T_P)
            (rb_full c).typed
      let m_rev (c : Fin J_act) : Test K ((arr_full c).A.prod (rb_full c).E) :=
        (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
            (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
          TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac (cd c).H_rev) P_L d_rev T_P)
            (rb_full c).typed
      let m_mid_full (c : Fin J_act) : Test K ((arr_full c).A.prod (rb_full c).E) :=
        (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
            (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
          TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac 1) P_L d_mid T_P)
            (rb_full c).typed
      let m_mid_U : Test K (arr_U.A.prod rb_U.E) :=
        (TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull
            (Env.local_fst (A := arr_U.A) (B := rb_U.E)) +
          TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_mid_U T_P)
            rb_U.typed
      let m_top_U : Test K (arr_U.A.prod rb_U.E) :=
        (TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull
            (Env.local_fst (A := arr_U.A) (B := rb_U.E)) +
          TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_top_U T_P)
            rb_U.typed
      let bg_full (c : Fin J_act) := TwoBand.Calibration.Period.background (rb_full c).C 1
      let bg_U := TwoBand.Calibration.Period.background rb_U.C 1
      let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
      let C_sweep : ℝ :=
        I.mass * (a.q : ℝ) *
          (u_step * (∑ ν : Word_U,
              (predictedWidth slots 𝒜_U n_U ord_U (fun p => decide (p.val < g₀ + 1))
                (a.width r₀) (Real.log (P_L : ℝ)) D₀ (polFacU n_p p_sel M_fac) ν +
              (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7))) -
            (Fintype.card Rest : ℝ) * (1 / (2 * (J_act : ℝ))) *
              ∑ c : Fin J_act, ∑ j : Fin N, (H - h j) *
                (factorPivotCount slots 𝒜_D ord_D true (cd c).M_c j +
                  (Module.finrank ℚ K : ℝ) * Real.log (((cd c).Q_pr j).val : ℝ)))
      ∀ (κ : ℝ) (_hκ : 0 < κ) (L_mod : ScaledModel v_sw κ) [L_mod.WindowLaws],
        ((m_top_U.read L_mod ⊔ bg_U.read L_mod.series).cost - (bg_U.read L_mod.series).cost) +
          ∑ c : Fin J_act, ((J_act : ℝ)⁻¹) •
            (((m_mid_full c).read L_mod ⊔ (bg_full c).read L_mod.series).cost - ((bg_full c).read L_mod.series).cost) ≤
        ((m_mid_U.read L_mod ⊔ bg_U.read L_mod.series).cost - (bg_U.read L_mod.series).cost) +
          (∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) •
            (((m_fwd c).read L_mod ⊔ (bg_full c).read L_mod.series).cost - ((bg_full c).read L_mod.series).cost)) +
          (∑ c : Fin J_act, (1 / (2 * (J_act : ℝ))) •
            (((m_rev c).read L_mod ⊔ (bg_full c).read L_mod.series).cost - ((bg_full c).read L_mod.series).cost)) +
          Asymptotic.const L_mod.U C_sweep) :
    let J_act : ℕ := J - 1
    let p_sel : Fin L := ⟨g₀, hg₀⟩
    let Word_full := ∀ p : Fin L, Fin (updateSize n_p p_sel (N + (k_x + 1)) p)
    let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
    let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
    let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
    let Word_U := ∀ p : Fin L, Fin (n_U p)
    let M_fwd_sel (c : Fin J_act) : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (cd c).M_c 0 0 1)
    let d_fwd (ν : Word_full) : ℝ :=
      d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h i | .inr _ => H
    let d_rev (ν : Word_full) : ℝ :=
      d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => H - h i.rev | .inr _ => 0
    let d_mid (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let u_step : ℝ := H / (2 * (J_act : ℝ))
    let d_mid_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let d_top_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2 + u_step
    let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
    let b_L : ℝ :=
      (Module.finrank ℚ K : ℝ) * (a.width r₀ - Real.log (P_L : ℝ)) -
        (Module.finrank ℚ K : ℝ) * D₀ *
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
              (n_p p : ℝ))
    let m_Z_U : ℝ := ((Finset.univ.filter fun c : Fin (n_U p_sel) =>
      (𝒜_U p_sel).isRes (ord_U p_sel c) = true).card : ℝ)
    2 * (((p_b + (k_x + 1) : ℕ) : ℝ) *
        (tensorCost arr_U (fun ν p d => (ν, p, d)) (fun _ => a.S.M) rb_U P (G ^ 300)
            (polFacU n_p p_sel M_fac) P_L T_P d_top_U -
         tensorCost arr_U (fun ν p d => (ν, p, d)) (fun _ => a.S.M) rb_U P (G ^ 300)
            (polFacU n_p p_sel M_fac) P_L T_P d_mid_U) -
      u_step * (((p_b + (k_x + 1) : ℕ) : ℝ) * b_L - m_Z_U * (Module.finrank ℚ K : ℝ) * D₀ +
        ((p_b + (k_x + 1) : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7))) +
      (𝔼 c : Fin J_act, ∑ j : Fin N, (H - h j) *
        (factorPivotCount slots 𝒜_D ord_D true (cd c).M_c j +
          (Module.finrank ℚ K : ℝ) * Real.log (((cd c).Q_pr j).val : ℝ))) ≤
    𝔼 c : Fin J_act,
      ((N + (k_x + 1) : ℕ) : ℝ) *
        (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
            (polFacFull n_p p_sel M_fac (M_fwd_sel c)) P_L T_P d_fwd +
         tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
            (polFacFull n_p p_sel M_fac (cd c).H_rev) P_L T_P d_rev -
         2 * tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
            (polFacFull n_p p_sel M_fac 1) P_L T_P d_mid) := by
  intro J_act p_sel Word_full n_U 𝒜_U ord_U Word_U M_fwd_sel d_fwd d_rev d_mid u_step d_mid_U d_top_U
    D₀ b_L m_Z_U
  let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
  have hJ_act : 0 < J_act := by omega
  have hJ_r : (0 : ℝ) < (J_act : ℝ) := Nat.cast_pos.mpr hJ_act
  let m_fwd (c : Fin J_act) : Test K ((arr_full c).A.prod (rb_full c).E) :=
    (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
        (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
      TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac (M_fwd_sel c)) P_L d_fwd T_P)
        (rb_full c).typed
  let m_rev (c : Fin J_act) : Test K ((arr_full c).A.prod (rb_full c).E) :=
    (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
        (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
      TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac (cd c).H_rev) P_L d_rev T_P)
        (rb_full c).typed
  let m_mid_full (c : Fin J_act) : Test K ((arr_full c).A.prod (rb_full c).E) :=
    (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
        (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
      TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac 1) P_L d_mid T_P)
        (rb_full c).typed
  let m_mid_U : Test K (arr_U.A.prod rb_U.E) :=
    (TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull
        (Env.local_fst (A := arr_U.A) (B := rb_U.E)) +
      TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_mid_U T_P)
        rb_U.typed
  let m_top_U : Test K (arr_U.A.prod rb_U.E) :=
    (TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull
        (Env.local_fst (A := arr_U.A) (B := rb_U.E)) +
      TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_top_U T_P)
        rb_U.typed
  let bg_full (c : Fin J_act) := TwoBand.Calibration.Period.background (rb_full c).C 1
  let bg_U := TwoBand.Calibration.Period.background rb_U.C 1
  let C_sweep : ℝ :=
    I.mass * (a.q : ℝ) *
      (u_step * (∑ ν : Word_U,
          (predictedWidth slots 𝒜_U n_U ord_U (fun p => decide (p.val < g₀ + 1))
            (a.width r₀) (Real.log (P_L : ℝ)) D₀ (polFacU n_p p_sel M_fac) ν +
          (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7))) -
        (Fintype.card Rest : ℝ) * (1 / (2 * (J_act : ℝ))) *
          ∑ c : Fin J_act, ∑ j : Fin N, (H - h j) *
            (factorPivotCount slots 𝒜_D ord_D true (cd c).M_c j +
              (Module.finrank ℚ K : ℝ) * Real.log (((cd c).Q_pr j).val : ℝ)))
  have hpure_test {Y₀ : Type} [Fintype Y₀] {J₀ : Type} [Fintype J₀]
      (st : TwoBand.Calibration.Period.MarkerState K Y₀)
      (idx : J₀ → LeafPath tree → Fin a.q → Y₀)
      (rb : TwoBand.Calibration.Period.Original st.R a.δ ta idx (fun _ => a.S.M) (G ^ 250))
      (out : (J₀ × Fin a.q) ⊕ (J₀ × Fin a.q) → TwoBand.Calibration.Period.Output K (J₀ × Fin a.q)) :
      ((TwoBand.Calibration.Period.before st.R (G ^ 300)).pull (Env.local_fst (A := st.A) (B := rb.E)) +
        TwoBand.Calibration.Period.outputs out rb.typed).Pure :=
    (Test.all_add ..).mpr ⟨TwoBand.Calibration.Period.pull_pure (Env.local_fst (A := st.A) (B := rb.E))
        (TwoBand.Calibration.Period.before_pure st.R (G ^ 300)),
      (TwoBand.Calibration.Period.outputs_taps out rb.typed).pure⟩
  have hcold := polarize_two_flags_cold_of_lab P v_sw hJ_act bg_U
    (TwoBand.Calibration.Period.approx_background rb_U.C 1)
    m_mid_U m_top_U (hpure_test arr_U _ rb_U _) (hpure_test arr_U _ rb_U _)
    bg_full (fun c => TwoBand.Calibration.Period.approx_background (rb_full c).C 1)
    m_fwd m_rev m_mid_full (fun c => hpure_test (arr_full c) _ (rb_full c) _)
    (fun c => hpure_test (arr_full c) _ (rb_full c) _) (fun c => hpure_test (arr_full c) _ (rb_full c) _)
    C_sweep hlab
  -- Divide by `I.mass * a.q * card Rest > 0` and match `tensorCost` & `predictedCost_uniform`!
  have hcard_U : (Fintype.card Word_U : ℝ) = ((p_b + (k_x + 1) : ℕ) : ℝ) * (Fintype.card Rest : ℝ) := by
    let e_WU : Fin (p_b + (k_x + 1)) × Rest ≃ Word_U :=
      { toFun := fun p => insWord n_p p_sel p.1 p.2
        invFun := fun ν => (polSelOf n_p p_sel ν, polRestOf n_p p_sel ν)
        left_inv := fun ⟨u_col, α⟩ => Prod.ext (polSelOf_insWord n_p p_sel u_col α) (polRestOf_insWord n_p p_sel u_col α)
        right_inv := fun ν => by
          funext p; by_cases hp : p = p_sel
          · subst hp; dsimp only [insWord, polSelOf]; rw [dite_eq_left rfl, Equiv.symm_apply_apply]
          · dsimp only [insWord, polRestOf]; rw [dite_eq_right hp, Equiv.symm_apply_apply] }
    rw [← Fintype.card_congr e_WU, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hcard_F : (Fintype.card Word_full : ℝ) = ((N + (k_x + 1) : ℕ) : ℝ) * (Fintype.card Rest : ℝ) := by
    let e_WF : Fin (N + (k_x + 1)) × Rest ≃ Word_full :=
      { toFun := fun p => insWord n_p p_sel p.1 p.2
        invFun := fun ν => (polSelOf n_p p_sel ν, polRestOf n_p p_sel ν)
        left_inv := fun ⟨idx, α⟩ => Prod.ext (polSelOf_insWord n_p p_sel idx α) (polRestOf_insWord n_p p_sel idx α)
        right_inv := fun ν => by
          funext p; by_cases hp : p = p_sel
          · subst hp; dsimp only [insWord, polSelOf]; rw [dite_eq_left rfl, Equiv.symm_apply_apply]
          · dsimp only [insWord, polRestOf]; rw [dite_eq_right hp, Equiv.symm_apply_apply] }
    rw [← Fintype.card_congr e_WF, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  let Z_norm : ℝ := I.mass * (a.q : ℝ) * (Fintype.card Rest : ℝ)
  have hZ_pos : 0 < Z_norm := by
    have hI : 0 < I.mass := I.mass_pos
    have hq : (0 : ℝ) < (a.q : ℝ) := Nat.cast_pos.mpr (NeZero.pos a.q)
    have hR : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  -- Compute exact `∑ ν : Word_U, predictedWidth ... ν = card Rest * ((p_b + k_x + 1) * b_L - m_Z_U * e * D₀)`!
  have hdet_U (p : Fin L) : IsUnit (polFacU (p_b := p_b) (k_x := k_x) n_p p_sel M_fac p).det := by
    dsimp only [polFacU]; split_ifs with hp
    · rw [Matrix.det_one]; exact isUnit_one
    · rw [Matrix.det_reindex_self]; exact hdet p
  have hsum_pw :
      (∑ ν : Word_U, predictedWidth slots 𝒜_U n_U ord_U (fun p => decide (p.val < g₀ + 1))
        (a.width r₀) (Real.log (P_L : ℝ)) D₀ (polFacU n_p p_sel M_fac) ν) =
      (Fintype.card Rest : ℝ) *
        (((p_b + (k_x + 1) : ℕ) : ℝ) * b_L - m_Z_U * (Module.finrank ℚ K : ℝ) * D₀) := by
    have hunif := predictedCost_uniform slots 𝒜_U n_U ord_U (fun p => decide (p.val < g₀ + 1))
      (a.width r₀) (Real.log (P_L : ℝ)) D₀ (polFacU n_p p_sel M_fac) hdet_U 1
    unfold predictedCost at hunif
    simp only [one_mul] at hunif
    have hcard_WU_pos : (0 : ℝ) < (Fintype.card Word_U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1 : (∑ ν : Word_U, predictedWidth slots 𝒜_U n_U ord_U (fun p => decide (p.val < g₀ + 1))
        (a.width r₀) (Real.log (P_L : ℝ)) D₀ (polFacU n_p p_sel M_fac) ν) =
        (Fintype.card Word_U : ℝ) * (𝔼 ν : Word_U, predictedWidth slots 𝒜_U n_U ord_U
          (fun p => decide (p.val < g₀ + 1)) (a.width r₀) (Real.log (P_L : ℝ)) D₀ (polFacU n_p p_sel M_fac) ν) := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, mul_div_cancel₀ _ hcard_WU_pos.ne']
    rw [h1, hunif, hcard_U]
    -- Compute `𝔼 ν : Word_U, #{p | (𝒜_U p).isRes (ord_U p (ν p)) = true} = ∑ p, (#res_p / n_U p)`!
    have hnp_U_pos (p : Fin L) : (0 : ℝ) < (n_U p : ℝ) :=
      Nat.cast_pos.mpr ((Fintype.card_pos_iff.mpr inferInstance).trans_eq (Fintype.card_fin _))
    have hcard_exp :
        (𝔼 ν : Word_U,
          ((Finset.univ.filter fun p : Fin L => (𝒜_U p).isRes (ord_U p (ν p)) = true).card : ℝ)) =
        ∑ p : Fin L,
          (((Finset.univ.filter fun c : Fin (n_U p) => (𝒜_U p).isRes (ord_U p c) = true).card : ℝ) /
            (n_U p : ℝ)) := by
      have hboole (ν : Word_U) :
          ((Finset.univ.filter fun p : Fin L => (𝒜_U p).isRes (ord_U p (ν p)) = true).card : ℝ) =
            ∑ p : Fin L, if (𝒜_U p).isRes (ord_U p (ν p)) = true then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      simp_rw [hboole]; rw [Finset.expect_sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      let f_p (c : Fin (n_U p)) : ℝ := if (𝒜_U p).isRes (ord_U p c) = true then 1 else 0
      have hsum_c : (∑ ν : Word_U, f_p (ν p)) =
          ((Fintype.card Word_U : ℝ) / (n_U p : ℝ)) * ∑ c : Fin (n_U p), f_p c := by
        let y (q : Fin L) (c : Fin (n_U q)) : ℝ := if h : q = p then f_p (h ▸ c) else 1
        have hterm (ν : Word_U) : ∏ q : Fin L, y q (ν q) = f_p (ν p) := by
          rw [Finset.prod_eq_single p]; { simp [y] }; { intro q _ hqp; simp [y, hqp] }; { intro h; exact (h (Finset.mem_univ _)).elim }
        have hps : (∑ ν : Word_U, f_p (ν p)) = ∏ q : Fin L, ∑ c : Fin (n_U q), y q c := by
          simp_rw [← hterm]; exact (Fintype.prod_sum y).symm
        rw [hps, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
        have hp_fac : ∑ c : Fin (n_U p), y p c = ∑ c : Fin (n_U p), f_p c := by simp [y]
        have hother : ∏ q ∈ Finset.univ.erase p, ∑ c : Fin (n_U q), y q c =
            (Fintype.card Word_U : ℝ) / (n_U p : ℝ) := by
          have h1' : ∏ q ∈ Finset.univ.erase p, ∑ c : Fin (n_U q), y q c = ∏ q ∈ Finset.univ.erase p, (n_U q : ℝ) :=
            Finset.prod_congr rfl fun q hq => by simp [y, (Finset.mem_erase.mp hq).1]
          rw [h1', Fintype.card_pi, Nat.cast_prod]; simp_rw [Fintype.card_fin]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), mul_div_cancel_left₀ _ (hnp_U_pos p).ne']
        rw [hp_fac, hother, mul_comm]
      change (∑ ν : Word_U, f_p (ν p)) / _ = _
      rw [hsum_c, show (∑ c : Fin (n_U p), f_p c) =
        ((Finset.univ.filter fun c : Fin (n_U p) => (𝒜_U p).isRes (ord_U p c) = true).card : ℝ) from by
          dsimp only [f_p]; rw [Finset.sum_boole]]
      field_simp [hcard_WU_pos.ne', (hnp_U_pos p).ne']
    have herase_eq :
        (∑ p ∈ Finset.univ.erase p_sel,
          (((Finset.univ.filter fun c : Fin (n_U p) => (𝒜_U p).isRes (ord_U p c) = true).card : ℝ) / (n_U p : ℝ))) =
        ∑ p ∈ Finset.univ.erase p_sel,
          (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) / (n_p p : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ p_sel := (Finset.mem_erase.mp hp).1
      have hsz : n_U p = n_p p := by dsimp only [n_U, updateSize]; exact Function.update_of_ne hne _ _
      congr 1
      · congr 1
        refine Finset.card_bij (fun c _ => finCongr hsz c) (fun c hc => ?_)
          (fun c₁ _ c₂ _ h => (finCongr hsz).injective h)
          (fun c hc => ⟨(finCongr hsz).symm c, ?_, Equiv.apply_symm_apply _ _⟩)
        · rw [Finset.mem_filter] at hc ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hR := updateAlph_isRes_ne 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _) hne c
          exact hR.symm.trans hc.2
        · rw [Finset.mem_filter] at hc ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hR := updateAlph_isRes_ne 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _) hne
            ((finCongr hsz).symm c)
          simpa only [Equiv.apply_symm_apply] using hR.trans hc.2
      · exact_mod_cast hsz
    have hnU_sel : (n_U p_sel : ℝ) = ((p_b + (k_x + 1) : ℕ) : ℝ) := by
      dsimp only [n_U, updateSize]; rw [Function.update_self]
    have hpb_pos : (0 : ℝ) < ((p_b + (k_x + 1) : ℕ) : ℝ) := by positivity
    rw [Finset.expect_sub_distrib, Finset.expect_const (by simp), ← Finset.mul_expect, hcard_exp,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p_sel), herase_eq, hnU_sel]
    dsimp only [b_L, m_Z_U]
    field_simp [hpb_pos.ne']; ring
  -- Divide `hcold` by `Z_norm > 0` and rewrite every `bg.net P.C m / Z_norm` as `n_sel * tensorCost`!
  let C_PL : ℝ := (Module.finrank ℚ K : ℝ) * Real.log (P_L : ℝ) * T_P
  let C_U : ℝ := C_PL + TwoBand.Calibration.Period.budget arr_U.R (G ^ 300) /
    (I.mass * (a.q : ℝ) * (Fintype.card Word_U : ℝ))
  let C_F (c : Fin J_act) : ℝ := C_PL + TwoBand.Calibration.Period.budget (arr_full c).R (G ^ 300) /
    (I.mass * (a.q : ℝ) * (Fintype.card Word_full : ℝ))
  have hnet_U (d_v : Word_U → ℝ) :
      bg_U.net P.C ((TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_v T_P) rb_U.typed) /
        Z_norm =
      ((p_b + (k_x + 1) : ℕ) : ℝ) *
        (tensorCost arr_U (fun ν p d => (ν, p, d)) (fun _ => a.S.M) rb_U P (G ^ 300)
          (polFacU n_p p_sel M_fac) P_L T_P d_v + C_U) := by
    unfold tensorCost normalized relative
    dsimp only [Z_norm, bg_U, C_U, C_PL]; rw [hcard_U]
    have hpb_pos : (0 : ℝ) < ((p_b + (k_x + 1) : ℕ) : ℝ) := by positivity
    have hI_pos : 0 < I.mass := I.mass_pos
    have hq_pos : (0 : ℝ) < (a.q : ℝ) := Nat.cast_pos.mpr (NeZero.pos a.q)
    have hR_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hpb_pos.ne', hI_pos.ne', hq_pos.ne', hR_pos.ne']; ring
  have hnet_F (c : Fin J_act) (M_sel : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K))
      (d_v : Word_full → ℝ) :
      (bg_full c).net P.C ((TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac M_sel) P_L d_v T_P)
          (rb_full c).typed) / Z_norm =
      ((N + (k_x + 1) : ℕ) : ℝ) *
        (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
          (polFacFull n_p p_sel M_fac M_sel) P_L T_P d_v + C_F c) := by
    unfold tensorCost normalized relative
    dsimp only [Z_norm, bg_full, C_F, C_PL]; rw [hcard_F]
    have hN1_pos : (0 : ℝ) < ((N + (k_x + 1) : ℕ) : ℝ) := by positivity
    have hI_pos : 0 < I.mass := I.mass_pos
    have hq_pos : (0 : ℝ) < (a.q : ℝ) := Nat.cast_pos.mpr (NeZero.pos a.q)
    have hR_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hN1_pos.ne', hI_pos.ne', hq_pos.ne', hR_pos.ne']; ring
  have hC_div : C_sweep / Z_norm =
      u_step * (((p_b + (k_x + 1) : ℕ) : ℝ) * b_L - m_Z_U * (Module.finrank ℚ K : ℝ) * D₀ +
        ((p_b + (k_x + 1) : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7)) -
      (1 / 2 : ℝ) * (𝔼 c : Fin J_act, ∑ j : Fin N, (H - h j) *
        (factorPivotCount slots 𝒜_D ord_D true (cd c).M_c j +
          (Module.finrank ℚ K : ℝ) * Real.log (((cd c).Q_pr j).val : ℝ))) := by
    dsimp only [C_sweep, Z_norm]
    rw [Finset.sum_add_distrib, hsum_pw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_U,
      Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
    have hI_pos : 0 < I.mass := I.mass_pos
    have hq_pos : (0 : ℝ) < (a.q : ℝ) := Nat.cast_pos.mpr (NeZero.pos a.q)
    have hR_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hI_pos.ne', hq_pos.ne', hR_pos.ne', hJ_r.ne']
  have hres := cold_div_rearr hJ_r hZ_pos _ _ _ _ _ _ _ _ hcold
    (hnet_U d_top_U) (hnet_U d_mid_U)
    (fun c => hnet_F c (M_fwd_sel c) d_fwd)
    (fun c => hnet_F c (cd c).H_rev d_rev)
    (fun c => hnet_F c 1 d_mid) hC_div
  simpa only [add_sub_add_right_eq_sub, show ∀ (a b m K₀ : ℝ), (a + K₀) + (b + K₀) - 2 * (m + K₀) = a + b - 2 * m from
    fun _ _ _ _ => by ring] using hres

set_option maxHeartbeats 600000 in
/-- **Step 5c–6 (`polarize_two_flags_lab`)**:
instantiates `polarize_two_flags_lab_core` directly on `piMarkerState` and `family_of_runs` using
`polarize_two_flags_single_cand` and `TensorSweep.lem_C5_sweep_positive`. -/
private theorem polarize_two_flags_lab [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (he_eq : e = Module.finrank ℚ K)
    (hL_pos : 0 < L) (hJ_ge : 2 ≤ J) (hW : 0 < W)
    (hW_lt : W < Real.log ((U.Z.p none).v.resPrime.val : ℝ))
    (hdiscr : ‖(discr K : ℂ_[(U.Z.p none).v.resPrime])‖ = 1)
    (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) (hΔ : Δ_n * L ≤ r₀) (g₀ : ℕ) (hg₀ : g₀ < L)
    (cand_prev : Fin L → Fin J)
    {N k_x p_b : ℕ} [Nonempty (Fin k_x)]
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (hkeep_blank : ∀ j : Fin p_b, 𝒜_D.sym (ord_D (e_xd (.inr j))) = 0)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    {B_M : ℝ} (hB_M : 1 ≤ B_M) (hM_bd : ∀ p i l (ρ : K →+* ℂ), ‖ρ ((M_fac p i l : 𝓞 K) : K)‖ ≤ B_M)
    (hcramer_fac : ∀ p : Fin L,
      (((n_p p).factorial : ℝ) * B_M ^ (n_p p)) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (hcramer_U_sel :
      (((p_b + (k_x + 1)).factorial : ℝ) * B_M ^ (p_b + (k_x + 1))) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (h : Fin N → ℝ) (H : ℝ) (hseq : Antitone h) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H)
    (cd : Fin (J - 1) → CandMatchData slots 𝒜_D ord_D e_xd h H)
    (hQ_joint_inj : Function.Injective (fun cj : Fin (J - 1) × Fin N => (cd cj.1).Q_pr cj.2))
    (hQ_split : ∀ c j₀, IsSplitUnramified K ((cd c).Q_pr j₀))
    (hQ_ne_sweep : ∀ c j₀, (cd c).Q_pr j₀ ≠ (U.Z.p none).v.resPrime)
    (hU_rk : ∀ (c : Fin (J - 1)) (j₀ : Fin N) (v : FinPlace K),
      v ∈ pPlaces K ((cd c).Q_pr j₀).val →
      Submodule.span (OAI.NumberTheory.Beal.Width.Res v)
        (Set.range fun u_col : Fin (p_b + (k_x + 1)) =>
          ((reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c).map
            (OAI.NumberTheory.Beal.Width.Res.red v)).col u_col) = ⊤)
    {B_V : ℝ} (hB_V : 1 ≤ B_V)
    (hV_bd : ∀ (c : Fin (J - 1)) (u : ι_s) (lay_idx : Fin tree.numLeaves) (ρ : K →+* ℂ)
      (i : Fin N) (u_col : Fin (p_b + (k_x + 1))),
      ‖ρ ((∑ j : Fin N, (cd c).v_int u lay_idx i j *
        reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c j u_col : 𝓞 K) : K)‖ ≤ B_V)
    (hcramer_V :
      (((p_b + (k_x + 1)).factorial : ℝ) * B_V ^ (p_b + (k_x + 1))) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (hgain_jet : ∀ (c : Fin (J - 1)) (u : ι_s) (lay_idx : Fin tree.numLeaves),
      ∑ i : Fin N, ((cd c).w_jet u lay_idx i - h i) / 2 =
        (∑ j : Fin N,
          (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) (cd c).M_c) j : ℝ) *
            (H - h j)) / 2)
    (hgain_res : ∀ (c : Fin (J - 1)) (j₀ : Fin N)
      (v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}),
      ∑ i : Fin N, ((cd c).w_res j₀ v i - h i) / 2 = (H - h j₀) / 2)
    (d_rest : (∀ p : {p : Fin L // p ≠ ⟨g₀, hg₀⟩}, Fin (n_p p.1)) → ℝ)
    (hd_nn : ∀ α, 0 ≤ d_rest α)
    (hd_rest_anti : ∀ α₁ α₂, (∀ p, α₁ p ≤ α₂ p) → d_rest α₂ ≤ d_rest α₁)
    {T_P : ℝ} (hd_H : ∀ α, d_rest α + H ≤ T_P)
    (hTP_H : T_P ≤ G ^ 250) (hTP_top : 3 ^ tree.height * T_P ≤ G ^ 300)
    {P_L : ℕ} (hPL_pos : 0 < P_L) (hPL_ps : P_L.Coprime (U.Z.p none).v.resPrime.val)
    (hPL_Q : ∀ c j₀, P_L.Coprime ((cd c).Q_pr j₀).val)
    (run_full :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_full := updateSize n_p p_sel (N + (k_x + 1))
      let 𝒜_full := updateAlph 𝒜 p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
      let ord_full := updateOrd 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
      ∀ (c : Fin (J - 1)) (ν : ∀ p : Fin L, Fin (n_full p)),
        let cand_c : Fin J := (candOf c)
        let cand := Function.update cand_prev (levelOf L p_sel) cand_c
        let symOf : Fin L → Fin (k + 1) :=
          fun l => (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (ν (levelOf L l)))
        let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_full p).isRes (ord_full p (ν p)) = true).card
        let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) cand symOf (g₀ + 1)) (rawState a ta r_ν)
        TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
          (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    (run_U :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      let cand_base := Function.update cand_prev (levelOf L p_sel) (candZero hJ_ge)
      ∀ ν : (∀ p : Fin L, Fin (n_U p)),
        let symOf : Fin L → Fin (k + 1) :=
          fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))
        let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_U p).isRes (ord_U p (ν p)) = true).card
        let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) cand_base symOf (g₀ + 1)) (rawState a ta r_ν)
        TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
          (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    (hrun_agree : ∀ (c : Fin (J - 1))
      (ν_U : ∀ p : Fin L, Fin (updateSize n_p ⟨g₀, hg₀⟩ (p_b + (k_x + 1)) p)),
      HEq (run_full c ((wordFullSplitEquiv n_p ⟨g₀, hg₀⟩ e_xd).symm (.inr ν_U))) (run_U ν_U))
    {R_sh : ℝ}
    (hrun_U_bd :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      ∀ (ν : ∀ p : Fin L, Fin (n_U p)) z k_q (ρ : K →+* ℂ),
        let symOf : Fin L → Fin (k + 1) :=
          fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))
        let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_U p).isRes (ord_U p (ν p)) = true).card
        ‖ρ (((run_U ν).y z).coeff k_q : K)‖ ≤
          exp (a.width r_ν + (∑ p : LeafPath tree, subNominalLength U symOf (g₀ + 1) hg₀ p) / (e : ℝ) + R_sh))
    (hdom_fresh_U :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      let M_fac_U := polFacU (p_b := p_b) (k_x := k_x) n_p p_sel M_fac
      ∀ (ν : ∀ p : Fin L, Fin (n_U p)) (ρ : K →+* ℂ),
        let W₀ : ℝ := a.width r₀
        let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
        let Λ : ℝ := ((g₀ + 1 : ℕ) : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
        let D_ρ := W₀ + Λ / (e : ℝ) +
          ∑ p : Fin L, Real.log (gsDist ((M_fac_U p).map fun x => ρ (x : K))
            (factorScale slots (𝒜_U p) (ord_U p) (decide (p.val < g₀ + 1)) D₀) (ν p))
        let M_crt_all : ℕ := (U.Z.p none).v.resPrime.val ^ tree.numLeaves *
          ∏ c : Fin (J - 1), ∏ j₀ : Fin N, ((cd c).Q_pr j₀).val ^ (Module.finrank ℚ K)
        2 * digitConstant K * (M_crt_all : ℝ) ≤ exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ∧
        0 ≤ D_ρ - Real.log (P_L : ℝ) + R_sh + Real.log 2)
    {κ : ℝ} (hκ : 0 < κ) (L_mod : ScaledModel (U.Z.p none).v κ) [L_mod.WindowLaws] :
    let p_sel : Fin L := ⟨g₀, hg₀⟩
    let Rest := ∀ p : {p : Fin L // p ≠ p_sel}, Fin (n_p p.1)
    let n_full := updateSize n_p p_sel (N + (k_x + 1))
    let 𝒜_full := updateAlph 𝒜 p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
    let ord_full := updateOrd 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
    let Word_full := ∀ p : Fin L, Fin (n_full p)
    let pkt_full (c : Fin (J - 1)) (ν : Word_full) :=
      let cand := Function.update cand_prev (levelOf L p_sel) (candOf c)
      finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) cand
        (fun l => (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
        (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_full p).isRes (ord_full p (ν p)) = true).card))
    let arr_full (c : Fin (J - 1)) := piMarkerState (pkt_full c)
    let rb_full (c : Fin (J - 1)) : TwoBand.Calibration.Period.Original (arr_full c).R a.δ ta
        (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250) :=
      (family_of_runs (run_full c)).choose
    let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
    let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
    let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
    let Word_U := ∀ p : Fin L, Fin (n_U p)
    let cand_base := Function.update cand_prev (levelOf L p_sel) (candZero hJ_ge)
    let pkt_U (ν : Word_U) :=
      finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) cand_base
        (fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
        (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_U p).isRes (ord_U p (ν p)) = true).card))
    let arr_U := piMarkerState pkt_U
    let rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
        (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250) :=
      (family_of_runs run_U).choose
    let M_fwd_sel (c : Fin (J - 1)) : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (cd c).M_c 0 0 1)
    let d_fwd (ν : Word_full) : ℝ :=
      d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h i | .inr _ => H
    let d_rev (ν : Word_full) : ℝ :=
      d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => H - h i.rev | .inr _ => 0
    let d_mid (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let u_step : ℝ := H / (2 * ((J - 1 : ℕ) : ℝ))
    let d_mid_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let d_top_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2 + u_step
    let m_fwd (c : Fin (J - 1)) : Test K ((arr_full c).A.prod (rb_full c).E) :=
      (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
          (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac (M_fwd_sel c)) P_L d_fwd T_P)
          (rb_full c).typed
    let m_rev (c : Fin (J - 1)) : Test K ((arr_full c).A.prod (rb_full c).E) :=
      (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
          (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac (cd c).H_rev) P_L d_rev T_P)
          (rb_full c).typed
    let m_mid_full (c : Fin (J - 1)) : Test K ((arr_full c).A.prod (rb_full c).E) :=
      (TwoBand.Calibration.Period.before (arr_full c).R (G ^ 300)).pull
          (Env.local_fst (A := (arr_full c).A) (B := (rb_full c).E)) +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacFull n_p p_sel M_fac 1) P_L d_mid T_P)
          (rb_full c).typed
    let m_mid_U : Test K (arr_U.A.prod rb_U.E) :=
      (TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull
          (Env.local_fst (A := arr_U.A) (B := rb_U.E)) +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_mid_U T_P)
          rb_U.typed
    let m_top_U : Test K (arr_U.A.prod rb_U.E) :=
      (TwoBand.Calibration.Period.before arr_U.R (G ^ 300)).pull
          (Env.local_fst (A := arr_U.A) (B := rb_U.E)) +
        TwoBand.Calibration.Period.outputs (tensorOutputs (polFacU n_p p_sel M_fac) P_L d_top_U T_P)
          rb_U.typed
    let bg_full (c : Fin (J - 1)) := TwoBand.Calibration.Period.background (rb_full c).C 1
    let bg_U := TwoBand.Calibration.Period.background rb_U.C 1
    let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
    let C_sweep : ℝ :=
      I.mass * (a.q : ℝ) *
        (u_step * (∑ ν : Word_U,
            (predictedWidth slots 𝒜_U n_U ord_U (fun p => decide (p.val < g₀ + 1))
              (a.width r₀) (Real.log (P_L : ℝ)) D₀ (polFacU n_p p_sel M_fac) ν +
            (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7))) -
          (Fintype.card Rest : ℝ) * (1 / (2 * ((J - 1 : ℕ) : ℝ))) *
            ∑ c : Fin (J - 1), ∑ j : Fin N, (H - h j) *
              (factorPivotCount slots 𝒜_D ord_D true (cd c).M_c j +
                (Module.finrank ℚ K : ℝ) * Real.log (((cd c).Q_pr j).val : ℝ)))
    ((m_top_U.read L_mod ⊔ bg_U.read L_mod.series).cost - (bg_U.read L_mod.series).cost) +
      ∑ c : Fin (J - 1), (((J - 1 : ℕ) : ℝ)⁻¹) •
        (((m_mid_full c).read L_mod ⊔ (bg_full c).read L_mod.series).cost - ((bg_full c).read L_mod.series).cost) ≤
      ((m_mid_U.read L_mod ⊔ bg_U.read L_mod.series).cost - (bg_U.read L_mod.series).cost) +
        (∑ c : Fin (J - 1), (1 / (2 * ((J - 1 : ℕ) : ℝ))) •
          (((m_fwd c).read L_mod ⊔ (bg_full c).read L_mod.series).cost - ((bg_full c).read L_mod.series).cost)) +
        (∑ c : Fin (J - 1), (1 / (2 * ((J - 1 : ℕ) : ℝ))) •
          (((m_rev c).read L_mod ⊔ (bg_full c).read L_mod.series).cost - ((bg_full c).read L_mod.series).cost)) +
        Asymptotic.const L_mod.U C_sweep := by
  intro p_sel Rest n_full 𝒜_full ord_full Word_full pkt_full arr_full rb_full
    n_U 𝒜_U ord_U Word_U cand_base pkt_U arr_U rb_U
    M_fwd_sel d_fwd d_rev d_mid u_step d_mid_U d_top_U m_fwd m_rev m_mid_full m_mid_U m_top_U
    bg_full bg_U D₀ C_sweep
  have hJ_act : 0 < J - 1 := by omega
  have hJ_pos : 0 < J := by omega
  have hN_pos : 0 < N := by
    have : 0 < Fintype.card (Fin k_x ⊕ Fin p_b) := by rw [Fintype.card_sum]; exact Nat.add_pos_left Fintype.card_pos _
    rwa [Fintype.card_congr e_xd, Fintype.card_fin] at this
  have hH_nn : 0 ≤ H := by linarith only [hlo ⟨0, hN_pos⟩, hhi ⟨0, hN_pos⟩]
  have hTP_nn : 0 ≤ T_P := by
    have α0 : Rest := fun p => Classical.arbitrary _
    linarith only [hd_nn α0, hH_nn, hd_H α0]
  let p_s := (U.Z.p none).v.resPrime
  let sh_need : ℕ := ⌊(roundBound k (slotsNeeded (patternOfSlots σ slots) k e L J) u₀ v₀ τ W G + W) /
    Real.log (p_s.val : ℝ)⌋₊
  let D_max (c : Fin (J - 1)) (u : ι_s) (m_sh : Fin (sh_need + 1)) : Band :=
    ((slots u).band.scale (exp (U.Z.t (levelOf L p_sel, .inl (candOf c)) + θ)) (exp_pos _)).scale
      (freq (U.Z.p none).v κ m_sh.val)⁻¹ (inv_pos.mpr (freq_pos hκ))
  let E_base : ℝ := (p_s.val : ℝ) *
    ((Finset.univ : Finset (Schedule.Slot U.Z.P e L J)).inf'
      (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hL_pos⟩, .inl ⟨0, hJ_pos⟩)⟩)
      (fun s => (envBand U hκ hW s).lo)) * (3 ^ tree.height * T_P)
  let E_jets : ℝ := ∑ c : Fin (J - 1), ∑ u : ι_s, ∑ m_sh : Fin (sh_need + 1),
    (D_max c u m_sh).hi * (3 ^ tree.height * T_P)
  let b : Budget p_s :=
    mkBudget p_s (E := max 1 (max E_base E_jets))
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 (max E_base E_jets))) sh_need tree.numLeaves
  have hbn : 2 * tree.numLeaves ≤ b.n := mkBudget_two_mul_le p_s _ sh_need tree.numLeaves
  have hb_sh : sh_need ≤ b.shifts := le_rfl
  have hb_en : E_base ≤ b.energy := (le_max_left _ _).trans (le_max_right _ _)
  have hD_en (c : Fin (J - 1)) (u : ι_s) (m_sh : Fin (b.shifts + 1)) :
      (D_max c u m_sh).hi * (3 ^ tree.height * T_P) ≤ b.energy := by
    have hnn (c' : Fin (J - 1)) (u' : ι_s) (m' : Fin (sh_need + 1)) :
        0 ≤ (D_max c' u' m').hi * (3 ^ tree.height * T_P) :=
      mul_nonneg (D_max c' u' m').hi_pos.le (mul_nonneg (by positivity) hTP_nn)
    have h1 : (D_max c u m_sh).hi * (3 ^ tree.height * T_P) ≤ E_jets :=
      le_trans (Finset.single_le_sum (fun m' _ => hnn c u m') (Finset.mem_univ m_sh)) <|
        le_trans (Finset.single_le_sum (fun u' _ => Finset.sum_nonneg fun m' _ => hnn c u' m') (Finset.mem_univ u))
          (Finset.single_le_sum (fun c' _ => Finset.sum_nonneg fun u' _ =>
            Finset.sum_nonneg fun m' _ => hnn c' u' m') (Finset.mem_univ c))
    exact h1.trans ((le_max_right E_base E_jets).trans (le_max_right 1 _))
  have hD_le (c : Fin (J - 1)) (u : ι_s) (m_sh : Fin (b.shifts + 1)) :
      (D_max c u m_sh).scale (freq (U.Z.p none).v κ m_sh.val) (freq_pos hκ) ≤
        (slots u).band.scale (exp (U.Z.t (levelOf L p_sel, .inl (candOf c)) + θ)) (exp_pos _) := by
    rw [Band.le_iff]; dsimp only [D_max]
    simp only [Band.lo_scale, Band.hi_scale, ← mul_assoc, mul_inv_cancel₀ (freq_pos hκ).ne', one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hdet_U (p : Fin L) : IsUnit (polFacU (p_b := p_b) (k_x := k_x) n_p p_sel M_fac p).det := by
    dsimp only [polFacU]; split_ifs with hp
    · rw [Matrix.det_one]; exact isUnit_one
    · rw [Matrix.det_reindex_self]; exact hdet p
  have hM_bd_U (p : Fin L) (i l : Fin (n_U p)) (ρ : K →+* ℂ) :
      ‖ρ ((polFacU (p_b := p_b) (k_x := k_x) n_p p_sel M_fac p i l : 𝓞 K) : K)‖ ≤ B_M := by
    dsimp only [polFacU]; split_ifs with hp
    · simp only [Matrix.one_apply]
      split_ifs <;> simp [hB_M, le_trans zero_le_one hB_M]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply]; exact hM_bd p _ _ ρ
  have hcramer_U (p : Fin L) :
      (((n_U p).factorial : ℝ) * (max 1 B_M) ^ (n_U p)) ^ (Module.finrank ℚ K) < (p_s.val : ℝ) := by
    rw [max_eq_right hB_M]; dsimp only [n_U, updateSize]; by_cases hp : p = p_sel
    · subst hp; rw [Function.update_self]; exact hcramer_U_sel
    · rw [Function.update_of_ne hp]; exact hcramer_fac p
  refine polarize_two_flags_lab_core slots hdisj U hJ_ge a ta 𝒜 n_p ord r₀ Δ_n hg₀ cand_prev
    𝒜_D ord_D e_xd hkeep_blank M_fac h H hlo hhi cd hQ_joint_inj hQ_split hQ_ne_sweep hU_rk
    hB_V hV_bd hcramer_V hgain_jet hgain_res d_rest hd_nn hd_rest_anti hd_H hPL_Q hdom_fresh_U
    hκ L_mod b D_max (fun _ _ _ => rfl) hD_en arr_full rb_full arr_U rb_U ?_ ?_
  · intro _p_sel _Rest _Word_full _Word_U _M_fwd_sel _d_fwd _d_rev _d_mid _d_mid_U
      _R_mid_U _U_row _A_U _T _𝒥_jet _𝒥_res c
    have hsc := polarize_two_flags_single_cand slots U hε_tree a ta 𝒜 n_p ord r₀ Δ_n hg₀ cand_prev
      (candOf c) 𝒜_D ord_D e_xd hkeep_blank M_fac h H hseq hlo hhi (cd c)
      d_rest hd_nn hd_H hTP_H hTP_top P_L hκ L_mod b hbn (D_max c) (hD_le c) (hD_en c)
      cand_base (fun i => by
        have hne : levelOf L ⟨i.val, i.isLt.trans hg₀⟩ ≠ levelOf L p_sel := fun heq => by
          have hfin := congrArg (levelOf L) heq
          rw [levelOf_involutive L _, levelOf_involutive L _] at hfin
          exact Nat.ne_of_lt i.isLt (congrArg Fin.val hfin)
        exact Function.update_of_ne hne _ _)
      (run_full c) run_U (hrun_agree c)
    change _ ≤ _ at hsc
    refine asym_le_congr hsc (congrArg₂ (· - ·) (by congr 1) (by congr 1)) ?_
    exact congrArg₂ (· - ·) (congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· + ·) (by congr 6) (by congr 6))) (by congr 1)
  · intro _p_sel _n_U _𝒜_U _ord_U _Word_U _cand_base _d_mid_U _d_top_U _R_mid _R_top _T _D₀ _U_row
      sweepOrder hord_prod ht_anti extraJets hextra_disj extraRes hdom_U extraRead _Idx _wordOf _bef hjet hres
    have hsw := TensorSweep.lem_C5_sweep_positive slots hdisj U he_eq hL_pos hJ_pos hW hW_lt hdiscr hε_tree
      a ta 𝒜_U n_U ord_U r₀ Δ_n hΔ (g₀ + 1) hg₀ cand_base
      (polFacU (p_b := p_b) (k_x := k_x) n_p p_sel M_fac)
      hdet_U hM_bd_U hcramer_U run_U hrun_U_bd sweepOrder hord_prod d_mid_U d_top_U
      (fun ν => by dsimp only [d_mid_U]; linarith only [hH_nn, hd_nn (polRestOf n_p p_sel ν)])
      (fun ν => by dsimp only [d_mid_U, d_top_U, u_step]; linarith only [div_nonneg hH_nn (show (0 : ℝ) ≤ 2 * ((J - 1 : ℕ) : ℝ) by positivity)])
      ht_anti
      (fun ν => by
        dsimp only [d_top_U, u_step]
        have h1 : H / (2 * ((J - 1 : ℕ) : ℝ)) ≤ H / 2 := by
          have hJ1 : (1 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast hJ_act
          exact div_le_div_of_nonneg_left hH_nn (by positivity) (by linarith only [hJ1])
        linarith only [h1, hd_H (polRestOf n_p p_sel ν)])
      hTP_H hTP_top hPL_pos hPL_ps hκ L_mod b hbn hb_sh hb_en
      extraJets hextra_disj extraRes hdom_U extraRead
      (fun ν k_q it hit m_sh hm D_sub hDsub hDen W z hsee =>
        Eq.mp (by congr 1) (hjet ν k_q it hit hm D_sub hDsub hDen W z (sees_of_eq (by congr 1) hsee)))
      (fun ν k_q r => asym_le_congr (hres ν k_q r) (by congr 1) (by congr 1))
    change _ ≤ _ at hsw
    exact asym_le_congr hsw (by congr 1) (by congr 1)

set_option maxHeartbeats 600000 in
/-- **Step 7 (`polarize_two_flags_cold`)**:
instantiates `polarize_two_flags_cold_core` directly on `piMarkerState` and `family_of_runs` using
`polarize_two_flags_lab`, giving the final zero-scale `tensorCost` two-flag polarization inequality! -/
theorem polarize_two_flags_cold [Profiles] [IsGalois ℚ K]
    {ι_s : Type*} [Fintype ι_s] {k e L J M R D : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ}
    {bad : Finset ℕ} {tree : GateTree} {σ : Fin e ≃ Gal(K/ℚ)} {η : ℝ} {I : Sector}
    (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (U : CorrectedAssembly (patternOfSlots σ slots) k L J bad (fun a => runAut (σ a.2)) σ
      M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (he_eq : e = Module.finrank ℚ K)
    (hL_pos : 0 < L) (hJ_ge : 2 ≤ J) (hW : 0 < W)
    (hW_lt : W < Real.log ((U.Z.p none).v.resPrime.val : ℝ))
    (hdiscr : ‖(discr K : ℂ_[(U.Z.p none).v.resPrime])‖ = 1)
    (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    (𝒜 : Fin L → TensorAlphabet k) (n_p : Fin L → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin L, Fin (n_p p) ≃ (𝒜 p).Letter)
    (r₀ Δ_n : ℕ) (hΔ : Δ_n * L ≤ r₀) (g₀ : ℕ) (hg₀ : g₀ < L)
    (cand_prev : Fin L → Fin J)
    {N k_x p_b : ℕ} [Nonempty (Fin k_x)]
    (𝒜_D : TensorAlphabet k) (ord_D : Fin N ≃ 𝒜_D.Letter) (e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N)
    (hkeep_blank : ∀ j : Fin p_b, 𝒜_D.sym (ord_D (e_xd (.inr j))) = 0)
    (M_fac : ∀ p : Fin L, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    {B_M : ℝ} (hB_M : 1 ≤ B_M) (hM_bd : ∀ p i l (ρ : K →+* ℂ), ‖ρ ((M_fac p i l : 𝓞 K) : K)‖ ≤ B_M)
    (hcramer_fac : ∀ p : Fin L,
      (((n_p p).factorial : ℝ) * B_M ^ (n_p p)) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (hcramer_U_sel :
      (((p_b + (k_x + 1)).factorial : ℝ) * B_M ^ (p_b + (k_x + 1))) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (h : Fin N → ℝ) (H : ℝ) (hseq : Antitone h) (hlo : ∀ i, 0 ≤ h i) (hhi : ∀ i, h i ≤ H)
    (cd : Fin (J - 1) → CandMatchData slots 𝒜_D ord_D e_xd h H)
    (hQ_joint_inj : Function.Injective (fun cj : Fin (J - 1) × Fin N => (cd cj.1).Q_pr cj.2))
    (hQ_split : ∀ c j₀, IsSplitUnramified K ((cd c).Q_pr j₀))
    (hQ_ne_sweep : ∀ c j₀, (cd c).Q_pr j₀ ≠ (U.Z.p none).v.resPrime)
    (hU_rk : ∀ (c : Fin (J - 1)) (j₀ : Fin N) (v : FinPlace K),
      v ∈ pPlaces K ((cd c).Q_pr j₀).val →
      Submodule.span (OAI.NumberTheory.Beal.Width.Res v)
        (Set.range fun u_col : Fin (p_b + (k_x + 1)) =>
          ((reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c).map
            (OAI.NumberTheory.Beal.Width.Res.red v)).col u_col) = ⊤)
    {B_V : ℝ} (hB_V : 1 ≤ B_V)
    (hV_bd : ∀ (c : Fin (J - 1)) (u : ι_s) (lay_idx : Fin tree.numLeaves) (ρ : K →+* ℂ)
      (i : Fin N) (u_col : Fin (p_b + (k_x + 1))),
      ‖ρ ((∑ j : Fin N, (cd c).v_int u lay_idx i j *
        reverseUMatrix e_xd (cd c).R_c (cd c).M_c (cd c).U_c j u_col : 𝓞 K) : K)‖ ≤ B_V)
    (hcramer_V :
      (((p_b + (k_x + 1)).factorial : ℝ) * B_V ^ (p_b + (k_x + 1))) ^ (Module.finrank ℚ K) <
        ((U.Z.p none).v.resPrime.val : ℝ))
    (hgain_jet : ∀ (c : Fin (J - 1)) (u : ι_s) (lay_idx : Fin tree.numLeaves),
      ∑ i : Fin N, ((cd c).w_jet u lay_idx i - h i) / 2 =
        (∑ j : Fin N,
          (lastPivot (factorPivotSpace (slots u) 𝒜_D ord_D true (lay_idx.val + 1) (cd c).M_c) j : ℝ) *
            (H - h j)) / 2)
    (hgain_res : ∀ (c : Fin (J - 1)) (j₀ : Fin N)
      (v : {v : FinPlace K // v ∈ pPlaces K ((cd c).Q_pr j₀).val}),
      ∑ i : Fin N, ((cd c).w_res j₀ v i - h i) / 2 = (H - h j₀) / 2)
    (d_rest : (∀ p : {p : Fin L // p ≠ ⟨g₀, hg₀⟩}, Fin (n_p p.1)) → ℝ)
    (hd_nn : ∀ α, 0 ≤ d_rest α)
    (hd_rest_anti : ∀ α₁ α₂, (∀ p, α₁ p ≤ α₂ p) → d_rest α₂ ≤ d_rest α₁)
    {T_P : ℝ} (hd_H : ∀ α, d_rest α + H ≤ T_P)
    (hTP_H : T_P ≤ G ^ 250) (hTP_top : 3 ^ tree.height * T_P ≤ G ^ 300)
    {P_L : ℕ} (hPL_pos : 0 < P_L) (hPL_ps : P_L.Coprime (U.Z.p none).v.resPrime.val)
    (hPL_Q : ∀ c j₀, P_L.Coprime ((cd c).Q_pr j₀).val)
    (run_full :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_full := updateSize n_p p_sel (N + (k_x + 1))
      let 𝒜_full := updateAlph 𝒜 p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
      let ord_full := updateOrd 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
      ∀ (c : Fin (J - 1)) (ν : ∀ p : Fin L, Fin (n_full p)),
        let cand_c : Fin J := (candOf c)
        let cand := Function.update cand_prev (levelOf L p_sel) cand_c
        let symOf : Fin L → Fin (k + 1) :=
          fun l => (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (ν (levelOf L l)))
        let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_full p).isRes (ord_full p (ν p)) = true).card
        let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) cand symOf (g₀ + 1)) (rawState a ta r_ν)
        TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
          (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    (run_U :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      let cand_base := Function.update cand_prev (levelOf L p_sel) (candZero hJ_ge)
      ∀ ν : (∀ p : Fin L, Fin (n_U p)),
        let symOf : Fin L → Fin (k + 1) :=
          fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))
        let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_U p).isRes (ord_U p (ν p)) = true).card
        let x_ν := finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
          (fun p => Real.log p.share) cand_base symOf (g₀ + 1)) (rawState a ta r_ν)
        TwoBand.Calibration.Period.Run x_ν.A a.δ ta (G ^ 250)
          (TwoBand.Calibration.Period.input a.δ x_ν.R (fun p d => (p, d)) a.S.M))
    (hrun_agree : ∀ (c : Fin (J - 1))
      (ν_U : ∀ p : Fin L, Fin (updateSize n_p ⟨g₀, hg₀⟩ (p_b + (k_x + 1)) p)),
      HEq (run_full c ((wordFullSplitEquiv n_p ⟨g₀, hg₀⟩ e_xd).symm (.inr ν_U))) (run_U ν_U))
    {R_sh : ℝ}
    (hrun_U_bd :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      ∀ (ν : ∀ p : Fin L, Fin (n_U p)) z k_q (ρ : K →+* ℂ),
        let symOf : Fin L → Fin (k + 1) :=
          fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))
        let r_ν : ℕ := r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_U p).isRes (ord_U p (ν p)) = true).card
        ‖ρ (((run_U ν).y z).coeff k_q : K)‖ ≤
          exp (a.width r_ν + (∑ p : LeafPath tree, subNominalLength U symOf (g₀ + 1) hg₀ p) / (e : ℝ) + R_sh))
    (hdom_fresh_U :
      let p_sel : Fin L := ⟨g₀, hg₀⟩
      let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
      let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
      let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
      let M_fac_U := polFacU (p_b := p_b) (k_x := k_x) n_p p_sel M_fac
      ∀ (ν : ∀ p : Fin L, Fin (n_U p)) (ρ : K →+* ℂ),
        let W₀ : ℝ := a.width r₀
        let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
        let Λ : ℝ := ((g₀ + 1 : ℕ) : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength U p
        let D_ρ := W₀ + Λ / (e : ℝ) +
          ∑ p : Fin L, Real.log (gsDist ((M_fac_U p).map fun x => ρ (x : K))
            (factorScale slots (𝒜_U p) (ord_U p) (decide (p.val < g₀ + 1)) D₀) (ν p))
        let M_crt_all : ℕ := (U.Z.p none).v.resPrime.val ^ tree.numLeaves *
          ∏ c : Fin (J - 1), ∏ j₀ : Fin N, ((cd c).Q_pr j₀).val ^ (Module.finrank ℚ K)
        2 * digitConstant K * (M_crt_all : ℝ) ≤ exp (D_ρ - Real.log (P_L : ℝ) + R_sh) ∧
        0 ≤ D_ρ - Real.log (P_L : ℝ) + R_sh + Real.log 2)
    (P : WindowPrice.System K) :
    let p_sel : Fin L := ⟨g₀, hg₀⟩
    let n_full := updateSize n_p p_sel (N + (k_x + 1))
    let 𝒜_full := updateAlph 𝒜 p_sel (fullSelAlphabet 𝒜_D ord_D k_x)
    let ord_full := updateOrd 𝒜 n_p ord p_sel (fullSelAlphabet 𝒜_D ord_D k_x) (Equiv.refl _)
    let Word_full := ∀ p : Fin L, Fin (n_full p)
    let pkt_full (c : Fin (J - 1)) (ν : Word_full) :=
      let cand := Function.update cand_prev (levelOf L p_sel) (candOf c)
      finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) cand
        (fun l => (𝒜_full (levelOf L l)).sym (ord_full (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
        (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_full p).isRes (ord_full p (ν p)) = true).card))
    let arr_full (c : Fin (J - 1)) := piMarkerState (pkt_full c)
    let rb_full (c : Fin (J - 1)) : TwoBand.Calibration.Period.Original (arr_full c).R a.δ ta
        (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250) :=
      (family_of_runs (run_full c)).choose
    let n_U := updateSize n_p p_sel (p_b + (k_x + 1))
    let 𝒜_U := updateAlph 𝒜 p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank)
    let ord_U := updateOrd 𝒜 n_p ord p_sel (uSelAlphabet 𝒜_D ord_D e_xd hkeep_blank) (Equiv.refl _)
    let Word_U := ∀ p : Fin L, Fin (n_U p)
    let cand_base := Function.update cand_prev (levelOf L p_sel) (candZero hJ_ge)
    let pkt_U (ν : Word_U) :=
      finishAt (subprogram U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
        (fun p => Real.log p.share) cand_base
        (fun l => (𝒜_U (levelOf L l)).sym (ord_U (levelOf L l) (ν (levelOf L l)))) (g₀ + 1))
        (rawState a ta (r₀ - Δ_n * (Finset.univ.filter fun p : Fin L =>
          (𝒜_U p).isRes (ord_U p (ν p)) = true).card))
    let arr_U := piMarkerState pkt_U
    let rb_U : TwoBand.Calibration.Period.Original arr_U.R a.δ ta
        (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (G ^ 250) :=
      (family_of_runs run_U).choose
    let M_fwd_sel (c : Fin (J - 1)) : Matrix (Fin (N + (k_x + 1))) (Fin (N + (k_x + 1))) (𝓞 K) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (cd c).M_c 0 0 1)
    let d_fwd (ν : Word_full) : ℝ :=
      d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => h i | .inr _ => H
    let d_rev (ν : Word_full) : ℝ :=
      d_rest (polRestOf n_p p_sel ν) +
        match finSumFinEquiv.symm (polSelOf n_p p_sel ν) with | .inl i => H - h i.rev | .inr _ => 0
    let d_mid (ν : Word_full) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let u_step : ℝ := H / (2 * ((J - 1 : ℕ) : ℝ))
    let d_mid_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2
    let d_top_U (ν : Word_U) : ℝ := d_rest (polRestOf n_p p_sel ν) + H / 2 + u_step
    let D₀ : ℝ := ((Δ_n * tree.denom : ℕ) : ℝ) * Real.log (D : ℝ)
    let b_L : ℝ :=
      (Module.finrank ℚ K : ℝ) * (a.width r₀ - Real.log (P_L : ℝ)) -
        (Module.finrank ℚ K : ℝ) * D₀ *
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_p p) => (𝒜 p).isRes (ord p c) = true).card : ℝ) /
              (n_p p : ℝ))
    let m_Z_U : ℝ := ((Finset.univ.filter fun c : Fin (n_U p_sel) =>
      (𝒜_U p_sel).isRes (ord_U p_sel c) = true).card : ℝ)
    2 * (((p_b + (k_x + 1) : ℕ) : ℝ) *
        (tensorCost arr_U (fun ν p d => (ν, p, d)) (fun _ => a.S.M) rb_U P (G ^ 300)
            (polFacU n_p p_sel M_fac) P_L T_P d_top_U -
         tensorCost arr_U (fun ν p d => (ν, p, d)) (fun _ => a.S.M) rb_U P (G ^ 300)
            (polFacU n_p p_sel M_fac) P_L T_P d_mid_U) -
      u_step * (((p_b + (k_x + 1) : ℕ) : ℝ) * b_L - m_Z_U * (Module.finrank ℚ K : ℝ) * D₀ +
        ((p_b + (k_x + 1) : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * (R_sh + Real.log 2 + 7))) +
      (𝔼 c : Fin (J - 1), ∑ j : Fin N, (H - h j) *
        (factorPivotCount slots 𝒜_D ord_D true (cd c).M_c j +
          (Module.finrank ℚ K : ℝ) * Real.log (((cd c).Q_pr j).val : ℝ))) ≤
    𝔼 c : Fin (J - 1),
      ((N + (k_x + 1) : ℕ) : ℝ) *
        (tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
            (polFacFull n_p p_sel M_fac (M_fwd_sel c)) P_L T_P d_fwd +
         tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
            (polFacFull n_p p_sel M_fac (cd c).H_rev) P_L T_P d_rev -
         2 * tensorCost (arr_full c) (fun ν p d => (ν, p, d)) (fun _ => a.S.M) (rb_full c) P (G ^ 300)
            (polFacFull n_p p_sel M_fac 1) P_L T_P d_mid) := by
  intro p_sel n_full 𝒜_full ord_full Word_full pkt_full arr_full rb_full
    n_U 𝒜_U ord_U Word_U cand_base pkt_U arr_U rb_U
    M_fwd_sel d_fwd d_rev d_mid u_step d_mid_U d_top_U D₀ b_L m_Z_U
  refine polarize_two_flags_cold_core slots hJ_ge a ta 𝒜 n_p ord r₀ Δ_n hg₀ 𝒜_D ord_D e_xd hkeep_blank
    M_fac hdet h H cd d_rest G T_P R_sh P_L P (U.Z.p none).v arr_full rb_full arr_U rb_U ?_
  intro _J_act _p_sel _Rest _Word_full _n_U _𝒜_U _ord_U _Word_U _M_fwd_sel _d_fwd _d_rev _d_mid
    _u_step _d_mid_U _d_top_U _m_fwd _m_rev _m_mid_full _m_mid_U _m_top_U _bg_full _bg_U _D₀ _C_sweep
    _κ hκ L_mod _
  have hlab := polarize_two_flags_lab slots hdisj U he_eq hL_pos hJ_ge hW hW_lt hdiscr hε_tree
    a ta 𝒜 n_p ord r₀ Δ_n hΔ g₀ hg₀ cand_prev 𝒜_D ord_D e_xd hkeep_blank M_fac hdet
    hB_M hM_bd hcramer_fac hcramer_U_sel h H hseq hlo hhi cd hQ_joint_inj hQ_split hQ_ne_sweep
    hU_rk hB_V hV_bd hcramer_V hgain_jet hgain_res d_rest hd_nn hd_rest_anti hd_H hTP_H hTP_top
    hPL_pos hPL_ps hPL_Q run_full run_U hrun_agree hrun_U_bd hdom_fresh_U hκ L_mod
  change _ ≤ _ at hlab
  exact le_trans (le_of_eq (by congr 1)) (hlab.trans (le_of_eq (by congr 1)))

end TwoFlagPolarization

end TwoBand.Calibration.TheoremC
