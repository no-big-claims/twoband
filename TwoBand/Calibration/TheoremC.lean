import TwoBand.Calibration.TheoremCParams

/-!
# Theorem C · Full Assembly (`spectral-main.tex` §§7.1, 7.4–7.6)

Assembles **Theorem C (`thm:C`, `spectral-main.tex` L8750–8850 & L11681–11729)** on an arbitrary
window-price system `P : OAI.NumberTheory.Beal.WindowPrice.System K` on top of
`TwoBand.Calibration.TheoremCParams`:
1. `matCost_reindex_equiv`: exact `matCost` / `bg.net` invariance under word reindexing.
2. `thmC_canonRun` & `thmC_discrepancy_at`: canonical `Period.Run` selector (guaranteeing
   automatic `HEq` agreement on identical `MarkerState`s) and unified `prop_C5_discrepancy` wrapper.
3. `thmC_selected_bases`: level selection (`lem_C5_selection`) + two-flag polarization (`prop_C6_bases`).
4. `thmC_build_system`, `thm_C`, `thm_C_E0`, `thm_C_cyclotomic`: unconditional calibrated packet
   system with all five assertions `(1)`–`(5)` of Theorem C, directly pluggable into Bridge 3B.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.TheoremC

open Real Filter Topology NumberField Matrix
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets
open TwoBand.Calibration
open TwoBand.Calibration.Period
open TwoBand.Calibration.FullCalibration
open TwoBand.Calibration.TensorSweep
open TwoBand.Calibration.TensorSelection
open TwoBand.Calibration.Period.Schedule
open TwoBand.Calibration.Period.Schedule.CorrectedRoute
open TwoBand.Volume
open scoped BigOperators Classical OAI.NumberTheory.Beal.Jets

/-! ## Section 1 · Reindexing Invariance & Unimodular Tensor Products -/

section ReindexHelpers

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
/-- Product of unimodular factor matrices indexed by a finite type `ι` has unit determinant. -/
lemma isUnit_det_prod_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    [DecidableEq (∀ p : ι, Fin (n p))]
    (M : ∀ p : ι, Matrix (Fin (n p)) (Fin (n p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M p).det) :
    IsUnit (Matrix.of fun (α β : ∀ p : ι, Fin (n p)) => ∏ p : ι, M p (α p) (β p)).det := by
  have hinv : ∀ p, ∃ B : Matrix (Fin (n p)) (Fin (n p)) (𝓞 K), M p * B = 1 := fun p => by
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (M p)).mpr (hdet p)
    exact ⟨(u⁻¹ : _), by rw [← hu]; exact Units.mul_inv u⟩
  choose B hB using hinv
  let M_tot : Matrix (∀ p : ι, Fin (n p)) (∀ p : ι, Fin (n p)) (𝓞 K) :=
    Matrix.of fun α β => ∏ p : ι, M p (α p) (β p)
  let B_tot : Matrix (∀ p : ι, Fin (n p)) (∀ p : ι, Fin (n p)) (𝓞 K) :=
    Matrix.of fun α β => ∏ p : ι, B p (α p) (β p)
  have hmul : M_tot * B_tot = 1 := by
    refine Matrix.ext fun α γ => ?_
    simp only [Matrix.mul_apply, M_tot, B_tot, Matrix.of_apply, Matrix.one_apply]
    have hprod : (∑ β : (∀ p : ι, Fin (n p)), (∏ p : ι, M p (α p) (β p)) * ∏ p : ι, B p (β p) (γ p)) =
        ∏ p : ι, ∑ b : Fin (n p), M p (α p) b * B p b (γ p) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum fun p b => M p (α p) b * B p b (γ p)).symm
    rw [hprod]
    have hfac (p : ι) : (∑ b : Fin (n p), M p (α p) b * B p b (γ p)) =
        if α p = γ p then (1 : 𝓞 K) else 0 := by
      have := congrFun (congrFun (hB p) (α p)) (γ p)
      simpa only [Matrix.mul_apply, Matrix.one_apply] using this
    simp_rw [hfac]
    by_cases hαγ : α = γ
    · subst hαγ; simp
    · rw [ite_eq_right hαγ]
      have hne : ∃ p : ι, α p ≠ γ p := by
        by_contra hall; push Not at hall; exact hαγ (funext hall)
      obtain ⟨p, hp⟩ := hne
      exact Finset.prod_eq_zero (f := fun p : ι => if α p = γ p then (1 : 𝓞 K) else 0)
        (Finset.mem_univ p) (ite_eq_right hp)
  have hdet1 : M_tot.det * B_tot.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨B_tot.det, hdet1⟩

omit [Field K] [NumberField K] in
private lemma matrix_det_decEq_eq {α R : Type*} [Fintype α] [CommRing R]
    (d₁ d₂ : DecidableEq α) (M : Matrix α α R) :
    @Matrix.det α d₁ _ R _ M = @Matrix.det α d₂ _ R _ M := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma finset_sup_equiv {α β : Type} {γ : Type*} [Fintype α] [Fintype β]
    [SemilatticeSup γ] [OrderBot γ] (e : α ≃ β) (f : β → γ) :
    Finset.univ.sup (fun a : α => f (e a)) = Finset.univ.sup f :=
  le_antisymm
    (Finset.sup_le fun a _ => Finset.le_sup (f := f) (Finset.mem_univ (e a)))
    (Finset.sup_le fun b _ => by
      obtain ⟨a, rfl⟩ := e.surjective b
      exact Finset.le_sup (f := fun a => f (e a)) (Finset.mem_univ a))

/-- Core reindexing lemma for `Period.relative` and `matCost` when `pkt₁ = pkt₂ ∘ e_W` and
`run₁ = run₂ ∘ e_W` definitionally. -/
private lemma relative_reindex_equiv_comp [Profiles]
    {W₁ W₂ : Type} [Fintype W₁] [Nonempty W₁] [Fintype W₂] [Nonempty W₂]
    (e_W : W₁ ≃ W₂)
    {m_row q : ℕ} [NeZero q] {I : Sector} {tree : GateTree} {η : ℝ} {δ : 𝓞 K}
    {ta : TreeAngle tree η I} {H T_M : ℝ}
    (pkt₂ : W₂ → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin m_row))
    (B₂ : W₂ → LeafPath tree → Matrix (Fin q) (Fin m_row) (𝓞 K))
    (run₂ : ∀ w, TwoBand.Calibration.Period.Run (pkt₂ w).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt₂ w).R (fun p d => (p, d)) (B₂ w)))
    (M₁ : Matrix W₁ W₁ (𝓞 K)) (M₂ : Matrix W₂ W₂ (𝓞 K))
    (hM : ∀ w₁ w₁', M₁ w₁ w₁' = M₂ (e_W w₁) (e_W w₁'))
    (P_L : ℕ) (T_P : ℝ) (d₁ : W₁ → ℝ) (d₂ : W₂ → ℝ) (hd : ∀ w, d₁ w = d₂ (e_W w))
    {v : FinPlace K} {κ : ℝ} {b : TestPrice K} (hb : b.At v κ) :
    let arr₁ := piMarkerState (fun w => pkt₂ (e_W w))
    let arr₂ := piMarkerState pkt₂
    let rb₁ : TwoBand.Calibration.Period.Original arr₁.R δ ta (fun w p d => (w, p, d))
        (fun w => B₂ (e_W w)) H := (family_of_runs (fun w => run₂ (e_W w))).choose
    let rb₂ : TwoBand.Calibration.Period.Original arr₂.R δ ta (fun w p d => (w, p, d)) B₂ H :=
      (family_of_runs run₂).choose
    TwoBand.Calibration.Period.relative rb₁ (TwoBand.Calibration.Period.before arr₁.R T_M)
        (TwoBand.Calibration.Period.outputs (matOutputs M₁ P_L d₁ T_P) rb₁.typed) b =
      TwoBand.Calibration.Period.relative rb₂ (TwoBand.Calibration.Period.before arr₂.R T_M)
        (TwoBand.Calibration.Period.outputs (matOutputs M₂ P_L d₂ T_P) rb₂.typed) b := by
  intro arr₁ arr₂ rb₁ rb₂
  obtain ⟨e₁, _, hiso₁, hout₁, hread₁⟩ := (family_of_runs (fun w => run₂ (e_W w))).choose_spec
  obtain ⟨e₂, _, hiso₂, hout₂, hread₂⟩ := (family_of_runs run₂).choose_spec
  let φ_X : arr₁.X ≃ arr₂.X :=
    (Equiv.piCongrLeft' (fun w₂ => (pkt₂ w₂).X) e_W.symm).symm
  let φ_U : rb₁.U ≃ rb₂.U :=
    e₁.trans ((Equiv.piCongrLeft' (fun w₂ => (run₂ w₂).U) e_W.symm).symm.trans e₂.symm)
  let φ : arr₁.X × rb₁.U ≃ arr₂.X × rb₂.U := φ_X.prodCongr φ_U
  have hφ_symm_fst (z : arr₂.X × rb₂.U) (w₁ : W₁) : (φ.symm z).1 w₁ = z.1 (e_W w₁) := by
    change Equiv.piCongrLeft' (fun w₂ => (pkt₂ w₂).X) e_W.symm z.1 w₁ = z.1 (e_W w₁)
    simp [Equiv.piCongrLeft']
  have hφ_symm_snd (z : arr₂.X × rb₂.U) (w₁ : W₁) :
      e₁ (φ.symm z).2 w₁ = e₂ z.2 (e_W w₁) := by
    change e₁ (e₁.symm (Equiv.piCongrLeft' (fun w₂ => (run₂ w₂).U) e_W.symm (e₂ z.2))) w₁ = _
    rw [e₁.apply_symm_apply]
    simp [Equiv.piCongrLeft']
  have hφ_fst (z : arr₁.X × rb₁.U) (w₁ : W₁) : (φ z).1 (e_W w₁) = z.1 w₁ := by
    have h := hφ_symm_fst (φ z) w₁
    rw [φ.symm_apply_apply] at h
    exact h.symm
  have hφ_snd (z : arr₁.X × rb₁.U) (w₁ : W₁) : e₂ (φ z).2 (e_W w₁) = e₁ z.2 w₁ := by
    have h := hφ_symm_snd (φ z) w₁
    rw [φ.symm_apply_apply] at h
    exact h.symm
  have hφ_iso : (arr₁.A.prod rb₁.E).IsIso (arr₂.A.prod rb₂.E) φ := by
    intro I' z₁ z₂
    constructor
    · rintro ⟨h1, h2⟩
      have h2' := (hiso₁ I' z₁.2 z₂.2).mp h2
      refine ⟨fun w₂ => ?_, (hiso₂ I' _ _).mpr fun w₂ => ?_⟩
      · obtain ⟨w₁, rfl⟩ := e_W.surjective w₂
        rw [hφ_fst z₁ w₁, hφ_fst z₂ w₁]; exact h1 w₁
      · obtain ⟨w₁, rfl⟩ := e_W.surjective w₂
        rw [hφ_snd z₁ w₁, hφ_snd z₂ w₁]; exact h2' w₁
    · rintro ⟨h1, h2⟩
      have h2' := (hiso₂ I' _ _).mp h2
      refine ⟨fun w₁ => ?_, (hiso₁ I' z₁.2 z₂.2).mpr fun w₁ => ?_⟩
      · rw [← hφ_fst z₁ w₁, ← hφ_fst z₂ w₁]; exact h1 (e_W w₁)
      · rw [← hφ_snd z₁ w₁, ← hφ_snd z₂ w₁]; exact h2' (e_W w₁)
  have hφ_symm_iso : (arr₂.A.prod rb₂.E).IsIso (arr₁.A.prod rb₁.E) φ.symm := fun I' z₁ z₂ => by
    have h := hφ_iso I' (φ.symm z₁) (φ.symm z₂)
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at h
    exact h.symm
  have hφ_loc : (arr₁.A.prod rb₁.E).Local (arr₂.A.prod rb₂.E) φ :=
    fun _ _ _ h => (hφ_iso _ _ _).mp h
  have hout_eq (z : arr₁.X × rb₁.U) (w₁ : W₁) (k_q : Fin q) :
      rb₁.out z (w₁, k_q) = rb₂.out (φ z) (e_W w₁, k_q) := by
    have h1 := hout₁ z w₁ k_q
    have h2 := hout₂ (φ z) (e_W w₁) k_q
    rw [hφ_fst z w₁, hφ_snd z w₁] at h2
    exact h1.trans h2.symm
  have hbg_eq {ι : Type} {u : Ultrafilter ι} (L : Series u) :
      (TwoBand.Calibration.Period.background rb₁.C 1).read L =
        ((TwoBand.Calibration.Period.background rb₂.C 1).read L).comap (fun _ => φ) := by
    change rb₁.C.read L 1 = (rb₂.C.read L 1).comap (fun _ => φ)
    have hbg1 : rb₁.C.read L 1 =
        Finset.univ.sup fun j : W₁ =>
          ((run₂ (e_W j)).C.read L 1).comap
            (fun _ (z : arr₁.X × rb₁.U) => (z.1 j, e₁ z.2 j)) :=
      hread₁ L 1
    have hbg2 : rb₂.C.read L 1 =
        Finset.univ.sup fun j : W₂ =>
          ((run₂ j).C.read L 1).comap
            (fun _ (z : arr₂.X × rb₂.U) => (z.1 j, e₂ z.2 j)) :=
      hread₂ L 1
    rw [hbg1, hbg2, Read.comap_finset_sup (.of_forall fun _ => hφ_loc), ← finset_sup_equiv e_W]
    refine Finset.sup_congr rfl fun w₁ _ => ?_
    have hloc_w : (arr₂.A.prod rb₂.E).Local ((pkt₂ (e_W w₁)).A.prod (run₂ (e_W w₁)).E)
        (fun z => (z.1 (e_W w₁), e₂ z.2 (e_W w₁))) :=
      fun _ _ _ h => ⟨h.1 (e_W w₁), (hiso₂ _ _ _).mp h.2 (e_W w₁)⟩
    rw [Read.comap_comap (.of_forall fun _ => hloc_w) (.of_forall fun _ => hφ_loc)]
    congr 1; funext _ z
    simp only [hφ_fst z w₁, hφ_snd z w₁]
  have htest_eq (L : ScaledModel v κ) :
      ((TwoBand.Calibration.Period.before arr₁.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (matOutputs M₁ P_L d₁ T_P) rb₁.typed).read L =
      (((TwoBand.Calibration.Period.before arr₂.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (matOutputs M₂ P_L d₂ T_P) rb₂.typed).read L).comap
        (fun _ => φ) := by
    rw [Test.read_add, Test.read_add, Read.comap_sup (.of_forall fun _ => hφ_loc)]
    congr 1
    · rw [Test.read_pull, Test.read_pull, before_piMarkerState_read, before_piMarkerState_read,
        Read.comap_finset_sup (.of_forall fun _ => Env.local_fst),
        Read.comap_finset_sup (.of_forall fun _ => Env.local_fst),
        Read.comap_finset_sup (.of_forall fun _ => hφ_loc), ← finset_sup_equiv e_W]
      refine Finset.sup_congr rfl fun w₁ _ => ?_
      change (((TwoBand.Calibration.Period.before (pkt₂ (e_W w₁)).R T_M).read L).comap
          (B := fun _ => arr₁.A) (fun _ x => x w₁)).comap
          (B := fun _ => arr₁.A.prod rb₁.E) (fun _ => Prod.fst) =
        ((((TwoBand.Calibration.Period.before (pkt₂ (e_W w₁)).R T_M).read L).comap
          (B := fun _ => arr₂.A) (fun _ x => x (e_W w₁))).comap
          (B := fun _ => arr₂.A.prod rb₂.E) (fun _ => Prod.fst)).comap
          (B := fun _ => arr₁.A.prod rb₁.E) (fun _ => φ)
      have hl1 : arr₁.A.Local (pkt₂ (e_W w₁)).A (fun x => x w₁) := fun _ _ _ h => h w₁
      have hl2 : arr₂.A.Local (pkt₂ (e_W w₁)).A (fun x => x (e_W w₁)) := fun _ _ _ h => h (e_W w₁)
      have hl2_fst : (arr₂.A.prod rb₂.E).Local (pkt₂ (e_W w₁)).A (fun z => z.1 (e_W w₁)) :=
        fun _ _ _ h => (Env.local_fst h) (e_W w₁)
      rw [Read.comap_comap (.of_forall fun _ => hl1) (.of_forall fun _ => Env.local_fst),
        Read.comap_comap (.of_forall fun _ => hl2) (.of_forall fun _ => Env.local_fst),
        Read.comap_comap (.of_forall fun _ => hl2_fst) (.of_forall fun _ => hφ_loc)]
      congr 1; funext _ z; exact (hφ_fst z w₁).symm
    · rw [TwoBand.Calibration.Period.outputs, TwoBand.Calibration.Period.outputs,
        Test.read_sum, Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => hφ_loc)]
      let e_out : ((W₁ × Fin q) ⊕ (W₁ × Fin q)) ≃ ((W₂ × Fin q) ⊕ (W₂ × Fin q)) :=
        (e_W.prodCongr (Equiv.refl _)).sumCongr (e_W.prodCongr (Equiv.refl _))
      rw [← finset_sup_equiv e_out]
      refine Finset.sup_congr rfl fun jk _ => ?_
      rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read]
      cases jk with
      | inl jk =>
        change Read.tap (up (d₁ jk.1)) (fun _ (z : arr₁.X × rb₁.U) => ∑ ν, M₁ jk.1 ν * rb₁.out z (ν, jk.2)) =
          (Read.tap (up (d₂ (e_W jk.1))) (fun _ (z : arr₂.X × rb₂.U) => ∑ ν, M₂ (e_W jk.1) ν * rb₂.out z (ν, jk.2))).comap
            (fun _ => φ)
        rw [hd jk.1, Read.comap_tap (.of_forall fun _ => hφ_loc)]
        congr 1; funext _ z
        exact Fintype.sum_equiv e_W _ _ fun w₁ => by rw [hM jk.1 w₁, hout_eq z w₁ jk.2]
      | inr jk =>
        change Read.tap (up T_P) (fun _ (z : arr₁.X × rb₁.U) => modO P_L (rb₁.out z (jk.1, jk.2))) =
          (Read.tap (up T_P) (fun _ (z : arr₂.X × rb₂.U) => modO P_L (rb₂.out z (e_W jk.1, jk.2)))).comap
            (fun _ => φ)
        rw [Read.comap_tap (.of_forall fun _ => hφ_loc)]
        congr 1; funext _ z
        rw [hout_eq z jk.1 jk.2]
  exact background_net_eq_of_iso hb
    (TwoBand.Calibration.Period.approx_background rb₁.C 1)
    (TwoBand.Calibration.Period.approx_background rb₂.C 1) φ hφ_iso hbg_eq htest_eq

/-- General reindexing invariance for `Period.relative` and `matCost` under any equivalence
`e_W : W₁ ≃ W₂` with `pkt₁ w = pkt₂ (e_W w)` and `HEq (run₁ w) (run₂ (e_W w))`. -/
theorem matCost_reindex_equiv [Profiles]
    {W₁ W₂ : Type} [Fintype W₁] [Nonempty W₁] [Fintype W₂] [Nonempty W₂]
    (e_W : W₁ ≃ W₂)
    {m_row q : ℕ} [NeZero q] {I : Sector} {tree : GateTree} {η : ℝ} {δ : 𝓞 K}
    {ta : TreeAngle tree η I} {H T_M : ℝ}
    (pkt₁ : W₁ → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin m_row))
    (pkt₂ : W₂ → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin m_row))
    (hpkt : ∀ w, pkt₁ w = pkt₂ (e_W w))
    (B₁ : W₁ → LeafPath tree → Matrix (Fin q) (Fin m_row) (𝓞 K))
    (B₂ : W₂ → LeafPath tree → Matrix (Fin q) (Fin m_row) (𝓞 K))
    (hB : ∀ w, B₁ w = B₂ (e_W w))
    (run₁ : ∀ w, TwoBand.Calibration.Period.Run (pkt₁ w).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt₁ w).R (fun p d => (p, d)) (B₁ w)))
    (run₂ : ∀ w, TwoBand.Calibration.Period.Run (pkt₂ w).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt₂ w).R (fun p d => (p, d)) (B₂ w)))
    (hrun : ∀ w, HEq (run₁ w) (run₂ (e_W w)))
    (M₁ : Matrix W₁ W₁ (𝓞 K)) (M₂ : Matrix W₂ W₂ (𝓞 K))
    (hM : ∀ w₁ w₁', M₁ w₁ w₁' = M₂ (e_W w₁) (e_W w₁'))
    (P : WindowPrice.System K) (P_L : ℕ) (T_P : ℝ)
    (d₁ : W₁ → ℝ) (d₂ : W₂ → ℝ) (hd : ∀ w, d₁ w = d₂ (e_W w)) :
    let arr₁ := piMarkerState pkt₁
    let arr₂ := piMarkerState pkt₂
    let rb₁ : TwoBand.Calibration.Period.Original arr₁.R δ ta (fun w p d => (w, p, d)) B₁ H :=
      (family_of_runs run₁).choose
    let rb₂ : TwoBand.Calibration.Period.Original arr₂.R δ ta (fun w p d => (w, p, d)) B₂ H :=
      (family_of_runs run₂).choose
    matCost arr₁ (fun w p d => (w, p, d)) B₁ rb₁ P T_M M₁ P_L T_P d₁ =
      matCost arr₂ (fun w p d => (w, p, d)) B₂ rb₂ P T_M M₂ P_L T_P d₂ := by
  have hpkt' : pkt₁ = fun w => pkt₂ (e_W w) := funext hpkt
  have hB' : B₁ = fun w => B₂ (e_W w) := funext hB
  subst hpkt' hB'
  have hrun' : run₁ = fun w => run₂ (e_W w) := funext fun w => eq_of_heq (hrun w)
  subst hrun'
  intro arr₁ arr₂ rb₁ rb₂
  have hrel := relative_reindex_equiv_comp (T_M := T_M) e_W pkt₂ B₂ run₂ M₁ M₂ hM P_L T_P d₁ d₂ hd P.C_transfer
  have hbud : TwoBand.Calibration.Period.budget arr₁.R T_M = TwoBand.Calibration.Period.budget arr₂.R T_M := by
    rw [budget_piMarkerState, budget_piMarkerState]
    exact Fintype.sum_equiv e_W _ _ (fun _ => rfl)
  have hcard : Fintype.card W₁ = Fintype.card W₂ := Fintype.card_congr e_W
  unfold matCost TwoBand.Calibration.Period.normalized
  rw [hrel, hbud, hcard]

/-- `matCost` invariance between any two `Period.Original` witnesses satisfying the `family_of_runs`
specification on the same `pkt`/`run` (even when produced by different `Classical.choose` calls),
with entrywise equal matrices `M₁, M₂` and equal depths `d₁, d₂`. -/
private theorem matCost_eq_of_run_spec [Profiles]
    {W : Type} [Fintype W] [Nonempty W]
    {m_row q : ℕ} [NeZero q] {I : Sector} {tree : GateTree} {η : ℝ} {δ : 𝓞 K}
    {ta : TreeAngle tree η I} {H T_M : ℝ}
    (pkt : W → TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin m_row))
    (B : W → LeafPath tree → Matrix (Fin q) (Fin m_row) (𝓞 K))
    (run : ∀ w, TwoBand.Calibration.Period.Run (pkt w).A δ ta H
      (TwoBand.Calibration.Period.input δ (pkt w).R (fun p d => (p, d)) (B w)))
    (rb₁ rb₂ : TwoBand.Calibration.Period.Original (piMarkerState pkt).R δ ta (fun w p d => (w, p, d)) B H)
    (hspec₁ : ∃ e₁ : rb₁.U ≃ ∀ w, (run w).U,
      rb₁.C.err = ∑ w, (run w).C.err ∧
      rb₁.E.IsIso (Env.pi fun w => (run w).E) e₁ ∧
      (∀ z w k_q, rb₁.out z (w, k_q) = ((run w).y (z.1 w, e₁ z.2 w)).coeff k_q) ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
        rb₁.C.read L s = Finset.univ.sup fun w : W =>
          ((run w).C.read L s).comap (B := fun _ => (Env.pi fun w' => (pkt w').A).prod rb₁.E)
            (fun _ z => (z.1 w, e₁ z.2 w))))
    (hspec₂ : ∃ e₂ : rb₂.U ≃ ∀ w, (run w).U,
      rb₂.C.err = ∑ w, (run w).C.err ∧
      rb₂.E.IsIso (Env.pi fun w => (run w).E) e₂ ∧
      (∀ z w k_q, rb₂.out z (w, k_q) = ((run w).y (z.1 w, e₂ z.2 w)).coeff k_q) ∧
      (∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
        rb₂.C.read L s = Finset.univ.sup fun w : W =>
          ((run w).C.read L s).comap (B := fun _ => (Env.pi fun w' => (pkt w').A).prod rb₂.E)
            (fun _ z => (z.1 w, e₂ z.2 w))))
    (M₁ M₂ : Matrix W W (𝓞 K)) (hM : ∀ w₁ w₂, M₁ w₁ w₂ = M₂ w₁ w₂)
    (P : WindowPrice.System K) (P_L : ℕ) (T_P : ℝ)
    (d₁ d₂ : W → ℝ) (hd : ∀ w, d₁ w = d₂ w) :
    matCost (piMarkerState pkt) (fun w p d => (w, p, d)) B rb₁ P T_M M₁ P_L T_P d₁ =
      matCost (piMarkerState pkt) (fun w p d => (w, p, d)) B rb₂ P T_M M₂ P_L T_P d₂ := by
  let arr := piMarkerState pkt
  obtain ⟨e₁, _, hiso₁, hout₁, hread₁⟩ := hspec₁
  obtain ⟨e₂, _, hiso₂, hout₂, hread₂⟩ := hspec₂
  let φ : arr.X × rb₁.U ≃ arr.X × rb₂.U := (Equiv.refl _).prodCongr (e₁.trans e₂.symm)
  have hφ_snd (z : arr.X × rb₁.U) (w : W) : e₂ (φ z).2 w = e₁ z.2 w := by
    change e₂ (e₂.symm (e₁ z.2)) w = e₁ z.2 w; rw [e₂.apply_symm_apply]
  have hφ_iso : (arr.A.prod rb₁.E).IsIso (arr.A.prod rb₂.E) φ := by
    intro I' z₁ z₂
    constructor
    · rintro ⟨h1, h2⟩
      have h2' := (hiso₁ I' z₁.2 z₂.2).mp h2
      exact ⟨h1, (hiso₂ I' _ _).mpr fun w => by rw [hφ_snd, hφ_snd]; exact h2' w⟩
    · rintro ⟨h1, h2⟩
      have h2' := (hiso₂ I' _ _).mp h2
      exact ⟨h1, (hiso₁ I' _ _).mpr fun w => by rw [← hφ_snd, ← hφ_snd]; exact h2' w⟩
  have hφ_loc : (arr.A.prod rb₁.E).Local (arr.A.prod rb₂.E) φ := fun _ _ _ h => (hφ_iso _ _ _).mp h
  have hout_eq (z : arr.X × rb₁.U) (w : W) (k_q : Fin q) :
      rb₁.out z (w, k_q) = rb₂.out (φ z) (w, k_q) := by
    rw [hout₁ z w k_q, hout₂ (φ z) w k_q, hφ_snd z w]; rfl
  have hbg_eq {ι : Type} {u : Ultrafilter ι} (L : Series u) :
      (TwoBand.Calibration.Period.background rb₁.C 1).read L =
        ((TwoBand.Calibration.Period.background rb₂.C 1).read L).comap (fun _ => φ) := by
    change rb₁.C.read L 1 = (rb₂.C.read L 1).comap (fun _ => φ)
    have hbg1 : rb₁.C.read L 1 =
        Finset.univ.sup fun w : W =>
          ((run w).C.read L 1).comap (fun _ (z : arr.X × rb₁.U) => (z.1 w, e₁ z.2 w)) :=
      hread₁ L 1
    have hbg2 : rb₂.C.read L 1 =
        Finset.univ.sup fun w : W =>
          ((run w).C.read L 1).comap (fun _ (z : arr.X × rb₂.U) => (z.1 w, e₂ z.2 w)) :=
      hread₂ L 1
    rw [hbg1, hbg2, Read.comap_finset_sup (.of_forall fun _ => hφ_loc)]
    refine Finset.sup_congr rfl fun w _ => ?_
    have hloc₂ : (arr.A.prod rb₂.E).Local ((pkt w).A.prod (run w).E)
        (fun z : arr.X × rb₂.U => (z.1 w, e₂ z.2 w)) :=
      fun _ _ _ ⟨h1, h2⟩ => ⟨h1 w, ((hiso₂ _ _ _).mp h2) w⟩
    rw [Read.comap_comap (.of_forall fun _ => hloc₂) (.of_forall fun _ => hφ_loc)]
    congr 1; funext _ z; exact Prod.ext rfl (hφ_snd z w).symm
  have htest_eq (L : ScaledModel P.v₀ 0) :
      ((TwoBand.Calibration.Period.before arr.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (matOutputs M₁ P_L d₁ T_P) rb₁.typed).read L =
      (((TwoBand.Calibration.Period.before arr.R T_M).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (matOutputs M₂ P_L d₂ T_P) rb₂.typed).read L).comap (fun _ => φ) := by
    rw [Test.read_add, Test.read_add, Read.comap_sup (.of_forall fun _ => hφ_loc)]
    congr 1
    · rw [Test.read_pull, Test.read_pull, Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => hφ_loc)]
      rfl
    · rw [TwoBand.Calibration.Period.outputs, TwoBand.Calibration.Period.outputs,
        Test.read_sum, Test.read_sum, Read.comap_finset_sup (.of_forall fun _ => hφ_loc)]
      refine Finset.sup_congr rfl fun jk _ => ?_
      rw [TwoBand.Calibration.Period.Output.test_read, TwoBand.Calibration.Period.Output.test_read]
      cases jk with
      | inl jk =>
        change Read.tap (up (d₁ jk.1)) (fun _ (z : arr.X × rb₁.U) => ∑ ν, M₁ jk.1 ν * rb₁.out z (ν, jk.2)) =
          (Read.tap (up (d₂ jk.1)) (fun _ (z : arr.X × rb₂.U) => ∑ ν, M₂ jk.1 ν * rb₂.out z (ν, jk.2))).comap (fun _ => φ)
        rw [hd jk.1, Read.comap_tap (.of_forall fun _ => hφ_loc)]
        congr 1; funext _ z
        exact Finset.sum_congr rfl fun w _ => by rw [hM jk.1 w, hout_eq z w jk.2]
      | inr jk =>
        change Read.tap (up T_P) (fun _ (z : arr.X × rb₁.U) => modO P_L (rb₁.out z (jk.1, jk.2))) =
          (Read.tap (up T_P) (fun _ (z : arr.X × rb₂.U) => modO P_L (rb₂.out z (jk.1, jk.2)))).comap (fun _ => φ)
        rw [Read.comap_tap (.of_forall fun _ => hφ_loc)]
        congr 1; funext _ z; rw [hout_eq z jk.1 jk.2]
  have hrel : TwoBand.Calibration.Period.relative rb₁ (TwoBand.Calibration.Period.before arr.R T_M)
      (TwoBand.Calibration.Period.outputs (matOutputs M₁ P_L d₁ T_P) rb₁.typed) P.C =
    TwoBand.Calibration.Period.relative rb₂ (TwoBand.Calibration.Period.before arr.R T_M)
      (TwoBand.Calibration.Period.outputs (matOutputs M₂ P_L d₂ T_P) rb₂.typed) P.C :=
    background_net_eq_of_iso P.C_transfer
      (TwoBand.Calibration.Period.approx_background rb₁.C 1)
      (TwoBand.Calibration.Period.approx_background rb₂.C 1) φ hφ_iso hbg_eq htest_eq
  unfold matCost TwoBand.Calibration.Period.normalized
  rw [hrel]

end ReindexHelpers

/-! ## Section 2 · Canonical `Period.Run` & Unified Discrepancy Wrapper -/

section CanonRunAndDiscrepancy

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {tree : GateTree} {k r : ℕ} [NeZero (k + r)]
variable {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
variable {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
variable {h_star slack ε_tol : ℝ} {a_max l : ℕ}

/-- Matrix entry bound `B_H_raw` appearing in `ThmCParams` (`hcramer_H`, `hlog_BH_bd`, `hW_max_bd`,
`hnorm_bd`, and `prop_C6_bases`). -/
def thmCBH (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l) : ℝ :=
  let N := (k + r) + (k + r)
  let e_d := Module.finrank ℚ K
  let b₀ := e_d * N + 1
  let D_max : ℝ := (N.factorial : ℝ) * pr.B_M ^ N
  let C_gs : ℝ := Real.sqrt N * pr.S_min⁻¹ * D_max ^ e_d
  let B_A : ℝ := Real.sqrt N * pr.B_M * pr.S_max
  let B_R : ℝ := 2 * Real.exp ((l : ℝ) ^ 3) * (C_gs * B_A + 1) + pr.C_K + (b₀ : ℝ)
  let B_bord : ℝ := max B_R ((2 * Real.exp ((l : ℝ) ^ 3)) ^ N)
  (pr.C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (pr.C_K * B_bord) ^ (N + 1))) *
      D_max ^ (e_d - 1) * ((N : ℝ) * pr.B_M + 1) + B_R * (N : ℝ) * pr.B_M + (b₀ : ℝ) + 1

/-- Raw reserve-step decrement `D₀ = (l^2 * tree.denom) * log D_step`. -/
def thmCD0 (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l) : ℝ :=
  ((l ^ 2 * tree.denom : ℕ) : ℝ) * Real.log (pr.D_step : ℝ)

lemma thmCD0_nonneg (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l) :
    0 ≤ thmCD0 pr := by
  unfold thmCD0
  have h1 : (1 : ℝ) ≤ (pr.D_step : ℝ) := by exact_mod_cast pr.hD_step_gt1.le
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)

lemma thmC_BM_ge1 (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l) :
    1 ≤ pr.B_M := by
  rw [pr.hB_M_eq]
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by
    have : 4 ≤ l := le_trans (le_max_left 4 a_max) pr.hl_ge
    exact_mod_cast (show 1 ≤ l by omega)
  exact hl1.trans (le_max_left _ _)

lemma thmC_Smin_pos (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l) :
    0 < pr.S_min := by
  rw [pr.hS_min_eq]; exact Real.exp_pos _

lemma thmC_Smax_ge1 (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l) :
    1 ≤ pr.S_max := by
  rw [pr.hS_max_eq]
  refine Real.one_le_exp (div_nonneg ?_ (Nat.cast_nonneg _))
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · exact (slots u).band.len_pos.le
  · exact le_rfl

lemma thmCBH_ge1 (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l) :
    1 ≤ thmCBH pr := by
  unfold thmCBH
  let N := (k + r) + (k + r)
  let e_d := Module.finrank ℚ K
  let b₀ := e_d * N + 1
  let D_max : ℝ := (N.factorial : ℝ) * pr.B_M ^ N
  let C_gs : ℝ := Real.sqrt N * pr.S_min⁻¹ * D_max ^ e_d
  let B_A : ℝ := Real.sqrt N * pr.B_M * pr.S_max
  let B_R : ℝ := 2 * Real.exp ((l : ℝ) ^ 3) * (C_gs * B_A + 1) + pr.C_K + (b₀ : ℝ)
  let B_bord : ℝ := max B_R ((2 * Real.exp ((l : ℝ) ^ 3)) ^ N)
  have hBM : 0 ≤ pr.B_M := zero_le_one.trans (thmC_BM_ge1 pr)
  have hCK : 0 ≤ pr.C_K := zero_le_one.trans pr.hC_K1
  have hSmin : 0 ≤ pr.S_min⁻¹ := inv_nonneg.mpr (thmC_Smin_pos pr).le
  have hSmax : 0 ≤ pr.S_max := zero_le_one.trans (thmC_Smax_ge1 pr)
  have hDmax : 0 ≤ D_max := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hBM _)
  have hCgs : 0 ≤ C_gs := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hSmin) (pow_nonneg hDmax _)
  have hBA : 0 ≤ B_A := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hBM) hSmax
  have hBR : 0 ≤ B_R := by
    have h1 : 0 ≤ 2 * Real.exp ((l : ℝ) ^ 3) * (C_gs * B_A + 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (add_nonneg (mul_nonneg hCgs hBA) zero_le_one)
    have h2 : (0 : ℝ) ≤ (b₀ : ℝ) := Nat.cast_nonneg _
    dsimp only [B_R]; linarith only [h1, hCK, h2]
  have hBb : 0 ≤ B_bord := hBR.trans (le_max_left _ _)
  have ht1 : 0 ≤ (pr.C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (pr.C_K * B_bord) ^ (N + 1))) *
      D_max ^ (e_d - 1) * ((N : ℝ) * pr.B_M + 1) :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hCK hBb)
      (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hCK hBb) _))))
      (pow_nonneg hDmax _)) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hBM) zero_le_one)
  have ht2 : 0 ≤ B_R * (N : ℝ) * pr.B_M := mul_nonneg (mul_nonneg hBR (Nat.cast_nonneg _)) hBM
  have ht3 : (0 : ℝ) ≤ (b₀ : ℝ) := Nat.cast_nonneg _
  change 1 ≤ (pr.C_K * B_bord + (1 + ((N + 1).factorial : ℝ) * (pr.C_K * B_bord) ^ (N + 1))) *
      D_max ^ (e_d - 1) * ((N : ℝ) * pr.B_M + 1) + B_R * (N : ℝ) * pr.B_M + (b₀ : ℝ) + 1
  linarith only [ht1, ht2, ht3]

lemma thmC_factorScale_bounds
    (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    {n : ℕ} (𝒜 : TensorAlphabet k) (ord : Fin n ≃ 𝒜.Letter) (built : Bool) (c : Fin n) :
    pr.S_min ≤ factorScale (actSlots slots) 𝒜 ord built (thmCD0 pr) c ∧
    factorScale (actSlots slots) 𝒜 ord built (thmCD0 pr) c ≤ pr.S_max := by
  rw [factorScale_actSlots]
  unfold factorScale
  have hD0_nn := thmCD0_nonneg pr
  have hSmin_eq : pr.S_min = Real.exp (-thmCD0 pr) := pr.hS_min_eq
  have hSmin_le1 : pr.S_min ≤ 1 := by
    rw [hSmin_eq]; exact Real.exp_le_one_iff.mpr (by linarith only [hD0_nn])
  have hSmax_ge1 := thmC_Smax_ge1 pr
  split_ifs with hres hpos
  · exact ⟨le_of_eq hSmin_eq, hSmin_eq ▸ hSmin_le1.trans hSmax_ge1⟩
  · have hlen_nn : 0 ≤ letterPatternLen slots 𝒜 (ord c) := by
      unfold letterPatternLen
      split_ifs with h
      · exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun u _ => by
          split_ifs
          · exact (slots u).band.len_pos.le
          · exact le_rfl
      · exact le_rfl
    have hlen_le : letterPatternLen slots 𝒜 (ord c) ≤ ∑ i : Fin k, rowWeight slots i := by
      unfold letterPatternLen
      rw [dite_eq_left hpos.2]
      refine Finset.single_le_sum (f := fun i : Fin k => rowWeight slots i) (fun i _ => ?_) (Finset.mem_univ _)
      exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun u _ => by
        split_ifs
        · exact (slots u).band.len_pos.le
        · exact le_rfl
    have h1 : 1 ≤ Real.exp (letterPatternLen slots 𝒜 (ord c) / (Module.finrank ℚ K : ℝ)) :=
      Real.one_le_exp (div_nonneg hlen_nn (Nat.cast_nonneg _))
    refine ⟨hSmin_le1.trans h1, ?_⟩
    rw [pr.hS_max_eq]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hlen_le (Nat.cast_nonneg _))
  · exact ⟨hSmin_le1, hSmax_ge1⟩

/-- Specification of a canonical `Period.Run` on a `MarkerState` `x'` at level `l`:
1. small normalized shadow error `≤ exp (-(log l)^4)`, and
2. minimal exponential norm bound simultaneously valid for EVERY `(c, g₀, cand, sym)` producing `x'`. -/
def CanonRunSpec (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    (x' : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin pr.a.q))
    (run : TwoBand.Calibration.Period.Run x'.A pr.a.δ pr.ta ((l : ℝ) ^ 250)
      (TwoBand.Calibration.Period.input pr.a.δ x'.R (fun p d => (p, d)) pr.a.S.M)) : Prop :=
  run.C.err / ((pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass) ≤
    Real.exp (-((Real.log (l : ℝ)) ^ 4)) ∧
  ∀ (c : ℕ) (_hc : c ≤ l) (g₀ : ℕ) (hg₀ : g₀ ≤ l)
      (cand : Fin l → Fin (l ^ 2)) (sym : Fin l → Fin (k + 1)),
    x' = finishAt (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
      (fun p => Real.log p.share) cand sym g₀) (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * c)) →
    ∀ z k_q (ρ : K →+* ℂ),
      ‖ρ (((run.y z).coeff k_q : 𝓞 K) : K)‖ ≤
        Real.exp (pr.a.width (l ^ 100 - l ^ 2 * c) +
          (∑ p : LeafPath tree, subNominalLength pr.U sym g₀ hg₀ p) / (pr.e : ℝ) + pr.R_sh)

/-- Existence of a `CanonRunSpec`-satisfying `Period.Run` for every subprogram packet state. -/
lemma exists_canonRun (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    (c : ℕ) (hc : c ≤ l) (g₀ : ℕ) (hg₀ : g₀ ≤ l)
    (cand : Fin l → Fin (l ^ 2)) (sym : Fin l → Fin (k + 1)) :
    let x' := finishAt (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
      (fun p => Real.log p.share) cand sym g₀) (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * c))
    ∃ run : TwoBand.Calibration.Period.Run x'.A pr.a.δ pr.ta ((l : ℝ) ^ 250)
      (TwoBand.Calibration.Period.input pr.a.δ x'.R (fun p d => (p, d)) pr.a.S.M),
      CanonRunSpec pr x' run := by
  intro x'
  let Idx := Fin (l + 1) × Fin (l + 1) × (Fin l → Fin (l ^ 2)) × (Fin l → Fin (k + 1))
  let mkState (τ : Idx) : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin pr.a.q) :=
    finishAt (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
      (fun p => Real.log p.share) τ.2.2.1 τ.2.2.2 τ.2.1.val)
      (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * τ.1.val))
  let S_set : Finset Idx := Finset.univ.filter fun τ => x' = mkState τ
  have hS_ne : S_set.Nonempty :=
    ⟨(⟨c, Nat.lt_succ_of_le hc⟩, ⟨g₀, Nat.lt_succ_of_le hg₀⟩, cand, sym),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let score (τ : Idx) : ℝ :=
    pr.a.width (l ^ 100 - l ^ 2 * τ.1.val) +
      (∑ p : LeafPath tree, subNominalLength pr.U τ.2.2.2 τ.2.1.val (Nat.le_of_lt_succ τ.2.1.isLt) p) /
        (pr.e : ℝ)
  obtain ⟨τ₀, hτ₀_mem, hτ₀_min⟩ := Finset.exists_min_image S_set score hS_ne
  have hx'_eq : x' = mkState τ₀ := (Finset.mem_filter.mp hτ₀_mem).2
  have hc₀ : τ₀.1.val ≤ l := Nat.le_of_lt_succ τ₀.1.isLt
  have hg₀' : τ₀.2.1.val ≤ l := Nat.le_of_lt_succ τ₀.2.1.isLt
  have hℓ_nn : 0 ≤ 100 * (Real.log (l : ℝ)) ^ 4 := by positivity
  have hH_nn : 0 ≤ (l : ℝ) ^ 250 := by positivity
  obtain ⟨run₀, herr₀, hbd₀⟩ := shadow_small_of_packet pr.U pr.a pr.ta
    (fun p => Real.log p.share) τ₀.2.2.1 τ₀.2.2.2 hg₀' rfl rfl pr.hε2 pr.hC_corr_nn
    (Nat.cast_nonneg l) hH_nn hℓ_nn pr.bas pr.hd_bas_nn pr.hbas_to pr.hbas_from
    (pr.hdom_leaf τ₀.1.val hc₀)
  have hSlog_eq :
      pr.a.width (l ^ 100 - l ^ 2 * τ₀.1.val) +
        (∑ p : LeafPath tree, subNominalLength pr.U τ₀.2.2.2 τ₀.2.1.val hg₀' p) / (pr.e : ℝ) +
        (tree.numLeaves : ℝ) * (productError tree k pr.e (l : ℝ) +
          (Real.log (max 1 (pr.a.q : ℝ)) + 2 * Real.log (max 1 (pr.a.C + pr.a.B)) + Real.log 2 + pr.d_bas)) +
        (tree.numInternal : ℝ) * (batchRingMulLog pr.bas pr.a.q pr.a.δ + 2 * (100 * (Real.log (l : ℝ)) ^ 4)) =
      score τ₀ + (pr.R_sh - pr.d_bas) := by
    rw [pr.hR_sh_eq]; dsimp only [score]; ring
  have hm_pos : 0 < (pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass :=
    mul_pos (Nat.cast_pos.mpr pr.a.hq) (sectorAt _ _).mass_pos
  have herr₀' : run₀.C.err / ((pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass) ≤
      Real.exp (-((Real.log (l : ℝ)) ^ 4)) := by
    refine (div_le_div_of_nonneg_right herr₀ hm_pos.le).trans ?_
    rw [hSlog_eq]
    exact pr.hrun_err_le τ₀.1.val hc₀ τ₀.2.1.val hg₀' τ₀.2.2.2
  have hbd₀' : ∀ z k_q (ρ : K →+* ℂ),
      ‖ρ (((run₀.y z).coeff k_q : 𝓞 K) : K)‖ ≤ Real.exp (score τ₀ + pr.R_sh) := by
    intro z k_q ρ
    refine (hbd₀ z k_q ρ).trans_eq ?_
    congr 1; rw [hSlog_eq]; ring
  -- Transport `run₀` along `hx'_eq.symm : mkState τ₀ = x'`.
  have hcast : ∀ (y : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin pr.a.q)),
      mkState τ₀ = y →
      ∃ run : TwoBand.Calibration.Period.Run y.A pr.a.δ pr.ta ((l : ℝ) ^ 250)
        (TwoBand.Calibration.Period.input pr.a.δ y.R (fun p d => (p, d)) pr.a.S.M),
        run.C.err / ((pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass) ≤
          Real.exp (-((Real.log (l : ℝ)) ^ 4)) ∧
        (∀ z k_q (ρ : K →+* ℂ),
          ‖ρ (((run.y z).coeff k_q : 𝓞 K) : K)‖ ≤ Real.exp (score τ₀ + pr.R_sh)) := by
    rintro _ rfl
    exact ⟨run₀, herr₀', hbd₀'⟩
  obtain ⟨run, herr, hbd⟩ := hcast x' hx'_eq.symm
  refine ⟨run, herr, fun c' hc' g₀'' hg₀'' cand' sym' hEq z k_q ρ => ?_⟩
  let τ' : Idx := (⟨c', Nat.lt_succ_of_le hc'⟩, ⟨g₀'', Nat.lt_succ_of_le hg₀''⟩, cand', sym')
  have hτ'_mem : τ' ∈ S_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
  have hle : score τ₀ ≤ score τ' := hτ₀_min τ' hτ'_mem
  exact (hbd z k_q ρ).trans (Real.exp_le_exp.mpr (by linarith only [hle]))

/-- Canonical `Period.Run` depending ONLY on the `MarkerState` `x'`! -/
def thmC_canonRun (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    (x' : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin pr.a.q))
    (h : ∃ run : TwoBand.Calibration.Period.Run x'.A pr.a.δ pr.ta ((l : ℝ) ^ 250)
      (TwoBand.Calibration.Period.input pr.a.δ x'.R (fun p d => (p, d)) pr.a.S.M),
      CanonRunSpec pr x' run) :
    TwoBand.Calibration.Period.Run x'.A pr.a.δ pr.ta ((l : ℝ) ^ 250)
      (TwoBand.Calibration.Period.input pr.a.δ x'.R (fun p d => (p, d)) pr.a.S.M) :=
  h.choose

lemma thmC_canonRun_spec (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    (x' : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin pr.a.q))
    (h : ∃ run : TwoBand.Calibration.Period.Run x'.A pr.a.δ pr.ta ((l : ℝ) ^ 250)
      (TwoBand.Calibration.Period.input pr.a.δ x'.R (fun p d => (p, d)) pr.a.S.M),
      CanonRunSpec pr x' run) :
    CanonRunSpec pr x' (thmC_canonRun pr x' h) :=
  h.choose_spec

lemma thmC_canonRun_heq (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    {x₁ x₂ : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin pr.a.q)}
    (h₁ : ∃ run, CanonRunSpec pr x₁ run)
    (h₂ : ∃ run, CanonRunSpec pr x₂ run) (hx : x₁ = x₂) :
    HEq (thmC_canonRun pr x₁ h₁) (thmC_canonRun pr x₂ h₂) := by
  subst hx; exact HEq.rfl

/-- Shared dominance lower bound discharging both `hdom_fresh` (`prop_C5_discrepancy`) and
`hdom_fresh_U` (`prop_C6_bases`) simultaneously! -/
lemma thmC_dom_fresh_bound
    (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    (𝒜 : Fin l → TensorAlphabet k) (n_p : Fin l → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin l, Fin (n_p p) ≃ (𝒜 p).Letter)
    (hn_le : ∀ p, n_p p ≤ ((k + r) + (k + r)) + ((if 0 < k then k else 1) + 1))
    (g₀ : ℕ) (M_fac : ∀ p : Fin l, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    (hM_bd : ∀ p i a (ρ : K →+* ℂ), ‖ρ ((M_fac p i a : 𝓞 K) : K)‖ ≤ thmCBH pr)
    {j_mod : ℕ} (hj_mod : j_mod < l + a_max)
    (j : ∀ p : Fin l, Fin (n_p p)) (ρ : K →+* ℂ) :
    let W₀ : ℝ := pr.a.width (l ^ 100)
    let D₀ : ℝ := thmCD0 pr
    let Λ : ℝ := (g₀ : ℝ) * ∑ p : LeafPath tree, oneLevelFillerLength pr.U p
    let D_ρ := W₀ + Λ / (pr.e : ℝ) +
      ∑ p : Fin l, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
        (factorScale (actSlots slots) (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (j p))
    let M_crt_all : ℕ := (pr.U.Z.p none).v.resPrime.val ^ tree.numLeaves *
      ∏ c : Fin (l ^ 2 - 1), ∏ j₀ : Fin ((k + r) + (k + r)), (pr.Q_pr c j₀).val ^ (Module.finrank ℚ K)
    2 * digitConstant K * (M_crt_all : ℝ) ≤
      Real.exp (D_ρ - Real.log ((pr.D_prod ^ (j_mod + 1) : ℕ) : ℝ) + pr.R_sh) ∧
    0 ≤ D_ρ - Real.log ((pr.D_prod ^ (j_mod + 1) : ℕ) : ℝ) + pr.R_sh + Real.log 2 := by
  intro W₀ D₀ Λ D_ρ M_crt_all
  let N_full := ((k + r) + (k + r)) + ((if 0 < k then k else 1) + 1)
  let e_d := Module.finrank ℚ K
  have he_pos : 0 < e_d := Module.finrank_pos
  have hBH1 : 1 ≤ thmCBH pr := thmCBH_ge1 pr
  have hSmin_pos : 0 < pr.S_min := thmC_Smin_pos pr
  have hSmax1 : 1 ≤ pr.S_max := thmC_Smax_ge1 pr
  have hD0_nn : 0 ≤ D₀ := thmCD0_nonneg pr
  have hU_full_ge1 : 1 ≤ Real.sqrt N_full * thmCBH pr * pr.S_max := by
    have hNf1 : (1 : ℝ) ≤ Real.sqrt N_full := by
      have : (1 : ℝ) ≤ (N_full : ℝ) := by dsimp only [N_full]; exact_mod_cast (show 1 ≤ N_full by omega)
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt this
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.sqrt N_full * thmCBH pr * pr.S_max :=
        mul_le_mul (mul_le_mul hNf1 hBH1 zero_le_one (Real.sqrt_nonneg _)) hSmax1 zero_le_one (by positivity)
  have hF_full_ge1 : 1 ≤ (N_full.factorial : ℝ) * thmCBH pr ^ N_full :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos N_full) (one_le_pow₀ hBH1)
  have hlog_gs_ge (p : Fin l) :
      -((N_full : ℝ) * (e_d : ℝ) *
        (D₀ + Real.log (Real.sqrt N_full * thmCBH pr * pr.S_max) +
          Real.log ((N_full.factorial : ℝ) * thmCBH pr ^ N_full))) ≤
      Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
        (factorScale (actSlots slots) (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (j p)) := by
    have hnp_pos : 0 < n_p p :=
      (Fintype.card_pos_iff.mpr inferInstance).trans_eq (Fintype.card_fin _)
    have hgs := gsDist_bounds_of_entry_bound (M_fac p)
      ((Matrix.isUnit_iff_isUnit_det _).mpr (hdet p))
      (factorScale (actSlots slots) (𝒜 p) (ord p) (decide (p.val < g₀)) D₀)
      hSmin_pos
      (fun c => (thmC_factorScale_bounds pr (𝒜 p) (ord p) (decide (p.val < g₀)) c).1)
      (fun c => (thmC_factorScale_bounds pr (𝒜 p) (ord p) (decide (p.val < g₀)) c).2)
      hBH1 (fun ρ' i a => hM_bd p i a ρ') ρ (j p)
    have hlo_raw := hgs.2.2 (Nat.cast_ne_zero.mpr hnp_pos.ne')
    let U_p : ℝ := Real.sqrt (n_p p) * thmCBH pr * pr.S_max
    let F_p : ℝ := ((n_p p).factorial : ℝ) * thmCBH pr ^ (n_p p)
    have hUp_ge1 : 1 ≤ U_p := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (n_p p) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hnp_pos)
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ Real.sqrt (n_p p) * thmCBH pr * pr.S_max :=
          mul_le_mul (mul_le_mul h1 hBH1 zero_le_one (Real.sqrt_nonneg _)) hSmax1 zero_le_one (by positivity)
    have hFp_ge1 : 1 ≤ F_p :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos _) (one_le_pow₀ hBH1)
    have hUp_le : U_p ≤ Real.sqrt N_full * thmCBH pr * pr.S_max :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hn_le p))) (zero_le_one.trans hBH1))
        (zero_le_one.trans hSmax1)
    have hFp_le : F_p ≤ (N_full.factorial : ℝ) * thmCBH pr ^ N_full :=
      mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (hn_le p)))
        (pow_le_pow_right₀ hBH1 (hn_le p)) (by positivity) (Nat.cast_nonneg _)
    have hden_pos : 0 < U_p ^ (n_p p - 1) * F_p ^ (e_d - 1) :=
      mul_pos (pow_pos (zero_lt_one.trans_le hUp_ge1) _) (pow_pos (zero_lt_one.trans_le hFp_ge1) _)
    have hnum_pos : 0 < pr.S_min ^ (n_p p) := pow_pos hSmin_pos _
    have hlog_lo : Real.log (pr.S_min ^ (n_p p) / (U_p ^ (n_p p - 1) * F_p ^ (e_d - 1))) ≤
        Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
          (factorScale (actSlots slots) (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (j p)) :=
      Real.log_le_log (div_pos hnum_pos hden_pos) hlo_raw
    rw [Real.log_div hnum_pos.ne' hden_pos.ne', Real.log_mul (pow_pos (zero_lt_one.trans_le hUp_ge1) _).ne'
        (pow_pos (zero_lt_one.trans_le hFp_ge1) _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, pr.hS_min_eq, Real.log_exp] at hlog_lo
    have hlogUp : Real.log U_p ≤ Real.log (Real.sqrt N_full * thmCBH pr * pr.S_max) :=
      Real.log_le_log (zero_lt_one.trans_le hUp_ge1) hUp_le
    have hlogFp : Real.log F_p ≤ Real.log ((N_full.factorial : ℝ) * thmCBH pr ^ N_full) :=
      Real.log_le_log (zero_lt_one.trans_le hFp_ge1) hFp_le
    have h1 : ((n_p p : ℕ) : ℝ) ≤ (N_full : ℝ) * (e_d : ℝ) := by
      have ha : ((n_p p : ℕ) : ℝ) ≤ (N_full : ℝ) := Nat.cast_le.mpr (hn_le p)
      have hb : (1 : ℝ) ≤ (e_d : ℝ) := by exact_mod_cast he_pos
      nlinarith only [ha, hb]
    have h2 : ((n_p p - 1 : ℕ) : ℝ) ≤ (N_full : ℝ) * (e_d : ℝ) := by
      have ha : ((n_p p - 1 : ℕ) : ℝ) ≤ (N_full : ℝ) := Nat.cast_le.mpr ((Nat.sub_le _ _).trans (hn_le p))
      have hb : (1 : ℝ) ≤ (e_d : ℝ) := by exact_mod_cast he_pos
      nlinarith only [ha, hb]
    have h3 : ((e_d - 1 : ℕ) : ℝ) ≤ (N_full : ℝ) * (e_d : ℝ) := by
      have ha : ((e_d - 1 : ℕ) : ℝ) ≤ (e_d : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      have hb : (1 : ℝ) ≤ (N_full : ℝ) := by dsimp only [N_full]; exact_mod_cast (show 1 ≤ N_full by omega)
      nlinarith only [ha, hb]
    have ht1 : ((n_p p : ℕ) : ℝ) * D₀ ≤ (N_full : ℝ) * (e_d : ℝ) * D₀ :=
      mul_le_mul_of_nonneg_right h1 hD0_nn
    have ht2 : ((n_p p - 1 : ℕ) : ℝ) * Real.log U_p ≤
        (N_full : ℝ) * (e_d : ℝ) * Real.log (Real.sqrt N_full * thmCBH pr * pr.S_max) :=
      mul_le_mul h2 hlogUp (Real.log_nonneg hUp_ge1) (by positivity)
    have ht3 : ((e_d - 1 : ℕ) : ℝ) * Real.log F_p ≤
        (N_full : ℝ) * (e_d : ℝ) * Real.log ((N_full.factorial : ℝ) * thmCBH pr ^ N_full) :=
      mul_le_mul h3 hlogFp (Real.log_nonneg hFp_ge1) (by positivity)
    have hD0_eq : ((l ^ 2 * tree.denom : ℕ) : ℝ) * Real.log (pr.D_step : ℝ) = D₀ := rfl
    rw [hD0_eq] at hlog_lo
    linarith only [hlog_lo, ht1, ht2, ht3]
  have hsum_gs : -((l : ℝ) ^ 80) ≤
      ∑ p : Fin l, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
        (factorScale (actSlots slots) (𝒜 p) (ord p) (decide (p.val < g₀)) D₀) (j p)) := by
    have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hlog_gs_ge p
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (l : ℝ) * ((N_full : ℝ) * (e_d : ℝ) *
        (D₀ + Real.log (Real.sqrt N_full * thmCBH pr * pr.S_max) +
          Real.log ((N_full.factorial : ℝ) * thmCBH pr ^ N_full))) ≤ (l : ℝ) ^ 80 := by
      have hb := pr.hlog_BH_bd
      dsimp only [N_full, e_d, D₀, thmCD0, thmCBH] at hb ⊢
      linarith only [hb]
    linarith only [h1, h2]
  have hW₀_ge : (l : ℝ) ^ 90 ≤ W₀ := by
    have h := (pr.ha_wide 0 (Nat.zero_le l)).1
    simpa only [mul_zero, Nat.sub_zero] using h
  have hΛ_nn : 0 ≤ Λ := by
    dsimp only [Λ]
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ => ?_)
    unfold oneLevelFillerLength
    refine Finset.sum_nonneg fun j_e _ => ?_
    rw [← tilingPlan_pieces_sum (pr.U.Z.P (p, j_e)) pr.U.Z.placed.degree]
    exact Finset.sum_nonneg fun fi hfi => (pr.U.Z.P (p, j_e)).piece_bounds pr.U.Z.placed.degree le_rfl fi hfi |>.1.le
  have hPL_le : Real.log ((pr.D_prod ^ (j_mod + 1) : ℕ) : ℝ) ≤ (l : ℝ) ^ 2 :=
    pr.hPL_log_bd j_mod hj_mod
  have hG4 : (4 : ℝ) ≤ (l : ℝ) := by
    have : 4 ≤ l := le_trans (le_max_left 4 a_max) pr.hl_ge
    exact_mod_cast this
  have hG89 : (l : ℝ) ^ 89 ≤ D_ρ - Real.log ((pr.D_prod ^ (j_mod + 1) : ℕ) : ℝ) + pr.R_sh := by
    have h1 : (l : ℝ) ^ 80 ≤ (l : ℝ) ^ 89 := pow_le_pow_right₀ (by linarith only [hG4]) (by norm_num)
    have h2 : (l : ℝ) ^ 2 ≤ (l : ℝ) ^ 89 := pow_le_pow_right₀ (by linarith only [hG4]) (by norm_num)
    have h3 : (4 : ℝ) * (l : ℝ) ^ 89 ≤ (l : ℝ) ^ 90 := by
      have : (l : ℝ) ^ 90 = (l : ℝ) * (l : ℝ) ^ 89 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hG4 (by positivity)
    have hΛ_div : 0 ≤ Λ / (pr.e : ℝ) := div_nonneg hΛ_nn (Nat.cast_nonneg _)
    have hG89_nn : (0 : ℝ) ≤ (l : ℝ) ^ 89 := by positivity
    dsimp only [D_ρ]
    linarith only [hW₀_ge, hΛ_div, hsum_gs, hPL_le, pr.hR_sh_nn, h1, h2, h3, hG89_nn]
  refine ⟨pr.hM_crt_bd.trans (Real.exp_le_exp.mpr hG89), ?_⟩
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hG89_nn : (0 : ℝ) ≤ (l : ℝ) ^ 89 := by positivity
  linarith only [hG89, hG89_nn, hlog2]

/-- Unified `prop_C5_discrepancy` wrapper at stage `g₀ ≤ l` for ANY alphabet family `(𝒜, n_p, ord)`
with `∀ p, n_p p ≤ N_full`, any unimodular `M_fac` with entries `≤ thmCBH pr`, any base depth
`s ∈ [l^6 / 2, 2 * l^6]`, any antitone `h_p ∈ [0, h_star]`, and any prefix index `j_mod < l + a_max`. -/
theorem thmC_discrepancy_at [Profiles] [Bose] [Degree.SegreTheory]
    (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (hh_star : 0 < h_star)
    (𝒜 : Fin l → TensorAlphabet k) (n_p : Fin l → ℕ) [∀ p, Nonempty (Fin (n_p p))]
    (ord : ∀ p : Fin l, Fin (n_p p) ≃ (𝒜 p).Letter)
    (hn_le : ∀ p, n_p p ≤ ((k + r) + (k + r)) + ((if 0 < k then k else 1) + 1))
    {g₀ : ℕ} (hg₀ : g₀ ≤ l)
    (cand : Fin l → Fin (l ^ 2))
    (M_fac : ∀ p : Fin l, Matrix (Fin (n_p p)) (Fin (n_p p)) (𝓞 K))
    (hdet : ∀ p, IsUnit (M_fac p).det)
    (hM_bd : ∀ p i a (ρ : K →+* ℂ), ‖ρ ((M_fac p i a : 𝓞 K) : K)‖ ≤ thmCBH pr)
    {s : ℝ} (hs_lo : (l : ℝ) ^ 6 / 2 ≤ s) (hs_hi : s ≤ 2 * (l : ℝ) ^ 6)
    (h_p : ∀ p : Fin l, Fin (n_p p) → ℝ)
    (hh_anti : ∀ p, Antitone (h_p p))
    (hh_range : ∀ p i, 0 ≤ h_p p i ∧ h_p p i ≤ h_star)
    {j_mod : ℕ} (hj_mod : j_mod < l + a_max)
    (P : WindowPrice.System K) :
    let Word := ∀ p : Fin l, Fin (n_p p)
    let symOf (ν : Word) (j : Fin l) : Fin (k + 1) :=
      (𝒜 (levelOf l j)).sym (ord (levelOf l j) (ν (levelOf l j)))
    let r_of (ν : Word) : ℕ :=
      l ^ 100 - l ^ 2 * (Finset.univ.filter fun p : Fin l => (𝒜 p).isRes (ord p (ν p)) = true).card
    let pkt (ν : Word) := finishAt
      (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
        (fun p => Real.log p.share) cand (symOf ν) g₀) (rawState pr.a pr.ta (r_of ν))
    let run (ν : Word) := thmC_canonRun pr (pkt ν)
      (exists_canonRun pr _ (Finset.card_filter_le _ _ |>.trans (by simp)) g₀ hg₀ cand (symOf ν))
    let arr := piMarkerState pkt
    let rb : TwoBand.Calibration.Period.Original arr.R pr.a.δ pr.ta (fun ν p d => (ν, p, d))
        (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) := (family_of_runs run).choose
    |tensorCost arr (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) rb P ((l : ℝ) ^ 300) M_fac
        (pr.D_prod ^ (j_mod + 1)) ((l : ℝ) ^ 200) (fun j => s + ∑ p : Fin l, h_p p (j p)) -
      predictedCost (actSlots slots) 𝒜 n_p ord (fun p => decide (p.val < g₀))
        (pr.a.width (l ^ 100)) (Real.log ((pr.D_prod ^ (j_mod + 1) : ℕ) : ℝ)) (thmCD0 pr)
        M_fac (fun j => s + ∑ p : Fin l, h_p p (j p))| ≤ (l : ℝ) ^ (2 / 3 : ℝ) := by
  intro Word symOf r_of pkt run arr rb
  have hl4 : 4 ≤ l := le_trans (le_max_left 4 a_max) pr.hl_ge
  have hl_pos : 0 < l := by omega
  have hG_ge4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl4
  have hG_pos : (0 : ℝ) < (l : ℝ) := by linarith only [hG_ge4]
  have hlog_nn : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg (by linarith only [hG_ge4])
  have hBH1 : 1 ≤ thmCBH pr := thmCBH_ge1 pr
  have hSmin_pos : 0 < pr.S_min := thmC_Smin_pos pr
  have hSmax1 : 1 ≤ pr.S_max := thmC_Smax_ge1 pr
  let N_full := ((k + r) + (k + r)) + ((if 0 < k then k else 1) + 1)
  have hD_prod_pos : 0 < pr.D_prod := by
    rw [pr.hD_prod_eq]; exact Finset.prod_pos fun p _ => p.property.pos
  have hPL_pos : 0 < pr.D_prod ^ (j_mod + 1) := pow_pos hD_prod_pos _
  have hD_prod_dvd_step : pr.D_prod ∣ pr.D_step := by
    rw [pr.hD_step_eq]; split_ifs with h
    · exact dvd_rfl
    · have : pr.D_prod = 1 := by omega
      rw [this]; exact one_dvd _
  have hfac : ∀ p ∈ (pr.D_prod ^ (j_mod + 1)).primeFactors, p ∣ pr.M_excl * pr.q_split.v.resPrime.val := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ pr.D_prod := hp_pr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
    have hstep : pr.D_prod ∣ pr.M_excl :=
      hD_prod_dvd_step.trans (by rw [pr.hM_excl_eq]; exact dvd_mul_right _ _)
    exact (hp_dvd.trans hstep).trans (dvd_mul_right _ _)
  have hcramer (p : Fin l) :
      (((n_p p).factorial : ℝ) * (max 1 (thmCBH pr)) ^ (n_p p)) ^ (Module.finrank ℚ K) <
        ((pr.U.Z.p none).v.resPrime.val : ℝ) := by
    rw [max_eq_right hBH1]
    have hle : ((n_p p).factorial : ℝ) * (thmCBH pr) ^ (n_p p) ≤
        (N_full.factorial : ℝ) * (thmCBH pr) ^ N_full :=
      mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (hn_le p)))
        (pow_le_pow_right₀ hBH1 (hn_le p)) (by positivity) (Nat.cast_nonneg _)
    exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hle _) pr.hcramer_H
  have havg_bounds (p : Fin l) :
      0 ≤ (∑ i : Fin (n_p p), h_p p i) / (n_p p : ℝ) ∧
      (∑ i : Fin (n_p p), h_p p i) / (n_p p : ℝ) ≤ h_star := by
    have hnp_pos : (0 : ℝ) < (n_p p : ℝ) :=
      Nat.cast_pos.mpr ((Fintype.card_pos_iff.mpr inferInstance).trans_eq (Fintype.card_fin _))
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hh_range p i).1) hnp_pos.le,
      (div_le_iff₀ hnp_pos).mpr ?_⟩
    calc ∑ i : Fin (n_p p), h_p p i ≤ ∑ _i : Fin (n_p p), h_star :=
          Finset.sum_le_sum fun i _ => (hh_range p i).2
      _ = h_star * (n_p p : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  let b₀ : ℝ := h_star * Real.sqrt (l : ℝ) * (Real.log (l : ℝ)) ^ 2
  let t_mgf : ℝ := 1 / (h_star * Real.sqrt (l : ℝ))
  let r_mgf : ℝ := 1 / Real.sqrt (l : ℝ)
  have hmgf_bd (p : Fin l) (i : Fin (n_p p)) :
      |t_mgf * (h_p p i - (∑ i' : Fin (n_p p), h_p p i') / (n_p p : ℝ))| ≤ r_mgf := by
    have ht_pos : 0 < t_mgf := by dsimp only [t_mgf]; positivity
    have habs : |h_p p i - (∑ i' : Fin (n_p p), h_p p i') / (n_p p : ℝ)| ≤ h_star :=
      abs_le.mpr ⟨by linarith only [(hh_range p i).1, (havg_bounds p).2],
        by linarith only [(hh_range p i).2, (havg_bounds p).1]⟩
    rw [abs_mul, abs_of_pos ht_pos]
    calc t_mgf * |h_p p i - (∑ i' : Fin (n_p p), h_p p i') / (n_p p : ℝ)|
        ≤ t_mgf * h_star := mul_le_mul_of_nonneg_left habs ht_pos.le
      _ = r_mgf := by dsimp only [t_mgf, r_mgf]; field_simp [hh_star.ne', (Real.sqrt_pos.mpr hG_pos).ne']
  have hsum_h_le (j : Word) : (∑ p : Fin l, h_p p (j p)) ≤ (l : ℝ) * h_star := by
    calc ∑ p : Fin l, h_p p (j p) ≤ ∑ _p : Fin l, h_star := Finset.sum_le_sum fun p _ => (hh_range p (j p)).2
      _ = (l : ℝ) * h_star := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_avg_le : (∑ p : Fin l, (∑ i' : Fin (n_p p), h_p p i') / (n_p p : ℝ)) ≤ (l : ℝ) * h_star := by
    calc ∑ p : Fin l, (∑ i' : Fin (n_p p), h_p p i') / (n_p p : ℝ)
        ≤ ∑ _p : Fin l, h_star := Finset.sum_le_sum fun p _ => (havg_bounds p).2
      _ = (l : ℝ) * h_star := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hW_max (j : Word) :
      predictedWidth (actSlots slots) 𝒜 n_p ord (fun p => decide (p.val < g₀))
        (pr.a.width (l ^ 100)) (Real.log ((pr.D_prod ^ (j_mod + 1) : ℕ) : ℝ))
        (((l ^ 2 * tree.denom : ℕ) : ℝ) * Real.log (pr.D_step : ℝ)) M_fac j ≤ (l : ℝ) ^ 104 := by
    unfold predictedWidth
    have hlogPL_nn : 0 ≤ Real.log ((pr.D_prod ^ (j_mod + 1) : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hPL_pos)
    have hterm (p : Fin l) :
        gammaJ (M_fac p) (factorScale (actSlots slots) (𝒜 p) (ord p) (decide (p.val < g₀)) (thmCD0 pr)) (j p) -
          factorPivotCount (actSlots slots) (𝒜 p) (ord p) (decide (p.val < g₀)) (M_fac p) (j p) ≤
        (Module.finrank ℚ K : ℝ) * Real.log (Real.sqrt N_full * thmCBH pr * pr.S_max) := by
      have hpiv_nn : 0 ≤ factorPivotCount (actSlots slots) (𝒜 p) (ord p) (decide (p.val < g₀)) (M_fac p) (j p) :=
        Finset.sum_nonneg fun u _ => mul_nonneg (actSlots slots u).band.len_pos.le
          (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      have hgam_le : gammaJ (M_fac p)
          (factorScale (actSlots slots) (𝒜 p) (ord p) (decide (p.val < g₀)) (thmCD0 pr)) (j p) ≤
          (Module.finrank ℚ K : ℝ) * Real.log (Real.sqrt N_full * thmCBH pr * pr.S_max) := by
        unfold gammaJ
        calc ∑ ρ : K →+* ℂ, Real.log (gsDist ((M_fac p).map fun x => ρ (x : K))
              (factorScale (actSlots slots) (𝒜 p) (ord p) (decide (p.val < g₀)) (thmCD0 pr)) (j p))
            ≤ ∑ _ρ : K →+* ℂ, Real.log (Real.sqrt N_full * thmCBH pr * pr.S_max) := by
              refine Finset.sum_le_sum fun ρ _ => ?_
              have hgs := gsDist_bounds_of_entry_bound (M_fac p)
                ((Matrix.isUnit_iff_isUnit_det _).mpr (hdet p))
                (factorScale (actSlots slots) (𝒜 p) (ord p) (decide (p.val < g₀)) (thmCD0 pr))
                hSmin_pos
                (fun c => (thmC_factorScale_bounds pr (𝒜 p) (ord p) (decide (p.val < g₀)) c).1)
                (fun c => (thmC_factorScale_bounds pr (𝒜 p) (ord p) (decide (p.val < g₀)) c).2)
                hBH1 (fun ρ' i a => hM_bd p i a ρ') ρ (j p)
              have hUp_le : Real.sqrt (n_p p) * thmCBH pr * pr.S_max ≤ Real.sqrt N_full * thmCBH pr * pr.S_max :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hn_le p))) (zero_le_one.trans hBH1))
                  (zero_le_one.trans hSmax1)
              exact Real.log_le_log hgs.1 (hgs.2.1.trans hUp_le)
          _ = (Module.finrank ℚ K : ℝ) * Real.log (Real.sqrt N_full * thmCBH pr * pr.S_max) := by
              rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
      linarith only [hgam_le, hpiv_nn]
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hterm p
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at hsum
    have h1 : (Module.finrank ℚ K : ℝ) * (pr.a.width (l ^ 100) - Real.log ((pr.D_prod ^ (j_mod + 1) : ℕ) : ℝ)) ≤
        (Module.finrank ℚ K : ℝ) * pr.a.width (l ^ 100) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hlogPL_nn) (Nat.cast_nonneg _)
    have hbd := pr.hW_max_bd
    dsimp only [N_full, thmCBH, thmCD0] at hsum hbd ⊢
    linarith only [h1, hsum, hbd]
  have hdisc := prop_C5_discrepancy (actSlots slots) (actSlots_disj slots hdisj) pr.U pr.hPB
    (Real.exp_pos _).le pr.hM_excl_pos
    (by rw [pr.hbad_eq]; exact Finset.subset_insert _ _)
    pr.q_split.v.resPrime.property
    (by rw [pr.hbad_eq]; exact Finset.mem_insert_self _ _)
    pr.hq_gt_R pr.he_eq hl_pos (by positivity)
    (by
      have hlog1 : (1 : ℝ) ≤ Real.log (l : ℝ) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (l : ℝ) := Real.log_le_log (Real.exp_pos 1) ((Real.exp_one_lt_d9.le).trans (by linarith only [hG_ge4]))
      have hpos : (0 : ℝ) < ((k : ℝ) + 2) := by positivity
      have hpow : (0 : ℝ) < (Real.log (l : ℝ)) ^ 8 := by positivity
      exact mul_pos hpos hpow)
    pr.hW_lt pr.hdiscr pr.hε_tree pr.hshift pr.a pr.ta 𝒜 n_p ord
    (l ^ 100) (l ^ 2)
    (by
      have hl1 : 1 ≤ l := by omega
      have : l ^ 2 * l = l ^ 3 := by ring
      rw [this]; exact Nat.pow_le_pow_right hl1 (by norm_num))
    g₀ hg₀
    (fun ν => pr.ha_H0 _ (Nat.sub_le _ _))
    cand M_fac hdet hM_bd hcramer run
    (by have := pr.hR_sh_nn; have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num); linarith only [this, pr.hR_sh_nn])
    (fun ν z k_q ρ => (thmC_canonRun_spec pr (pkt ν) _).2 _
      (Finset.card_filter_le _ _ |>.trans (by simp)) g₀ hg₀ cand (symOf ν) rfl z k_q ρ)
    s h_p hh_anti
    (b₀ := b₀) (t_mgf := t_mgf) (r_mgf := r_mgf) (T_P := (l : ℝ) ^ 200)
    (by dsimp only [b₀]; positivity)
    (by dsimp only [t_mgf]; positivity)
    (by
      dsimp only [r_mgf]
      refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hG_ge4]))
    hmgf_bd
    (fun j => add_nonneg (by linarith only [hs_lo, show (0 : ℝ) ≤ (l : ℝ) ^ 6 / 2 by positivity])
      (Finset.sum_nonneg fun p _ => (hh_range p (j p)).1))
    (fun j => by linarith only [hs_hi, hsum_h_le j, pr.hD_base_hi, show (0 : ℝ) ≤ b₀ by dsimp only [b₀]; positivity])
    (by
      have havg_nn : 0 ≤ ∑ p : Fin l, (∑ i' : Fin (n_p p), h_p p i') / (n_p p : ℝ) :=
        Finset.sum_nonneg fun p _ => (havg_bounds p).1
      linarith only [hs_lo, pr.hD_base_lo, havg_nn])
    (by linarith only [hs_hi, hsum_avg_le, pr.hD_base_hi])
    (pow_le_pow_right₀ (by linarith only [hG_ge4]) (by norm_num))
    pr.hTP_top hPL_pos (pr.hPL_ps j_mod hj_mod) hfac
    (fun ν => pr.hPL_dvd j_mod hj_mod _ (Finset.card_filter_le _ _ |>.trans (by simp)))
    (fun j ρ => by
      have hdom := thmC_dom_fresh_bound pr 𝒜 n_p ord hn_le g₀ M_fac hdet hM_bd hj_mod j ρ
      have hprod_ge1 : (1 : ℝ) ≤
          ((∏ c : Fin (l ^ 2 - 1), ∏ j₀ : Fin ((k + r) + (k + r)), (pr.Q_pr c j₀).val ^ Module.finrank ℚ K : ℕ) : ℝ) := by
        exact_mod_cast Finset.one_le_prod fun c _ => Finset.one_le_prod fun j₀ _ =>
          Nat.one_le_pow _ _ (pr.Q_pr c j₀).property.pos
      have hM_le : (((pr.U.Z.p none).v.resPrime.val : ℝ) ^ tree.numLeaves) ≤
          (((pr.U.Z.p none).v.resPrime.val ^ tree.numLeaves *
            ∏ c : Fin (l ^ 2 - 1), ∏ j₀ : Fin ((k + r) + (k + r)), (pr.Q_pr c j₀).val ^ Module.finrank ℚ K : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow]
        exact le_mul_of_one_le_right (by positivity) hprod_ge1
      have h2d_nn : 0 ≤ 2 * digitConstant K := by have := one_le_digitConstant K; positivity
      exact ⟨(mul_le_mul_of_nonneg_left hM_le h2d_nn).trans hdom.1, hdom.2⟩)
    (by positivity) hW_max P
  refine hdisc.trans ?_
  have hpt (ν : Word) :
      totalLoss (patternOfSlots pr.σ (actSlots slots)) k pr.e pr.D₁ pr.D₂ (l : ℝ) +
        (l : ℝ) ^ 200 * (Module.finrank ℚ K : ℝ) * pr.a.width (r_of ν) *
          rawSatErr pr.a (r_of ν) (Real.exp (-((Real.log (l : ℝ)) ^ 4))) +
        Real.exp (-(l : ℝ)) +
        (run ν).C.err / ((pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass) +
        (Real.exp ((l : ℝ) * r_mgf ^ 2 - t_mgf * b₀) / t_mgf) * (l : ℝ) ^ 104 +
        (b₀ + Real.exp ((l : ℝ) * r_mgf ^ 2 - t_mgf * b₀) / t_mgf) *
          ((Module.finrank ℚ K : ℝ) * (pr.R_sh + Real.log 2 + 7)) ≤ (l : ℝ) ^ (2 / 3 : ℝ) := by
    have herr_ν : (run ν).C.err / ((pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass) ≤
        Real.exp (-((Real.log (l : ℝ)) ^ 4)) := (thmC_canonRun_spec pr (pkt ν) _).1
    have hA := pr.hA_G_bd (Finset.univ.filter fun p : Fin l => (𝒜 p).isRes (ord p (ν p)) = true).card
      (Finset.card_filter_le _ _ |>.trans (by simp))
    dsimp only [b₀, t_mgf, r_mgf, r_of] at hA herr_ν ⊢
    linarith only [herr_ν, hA]
  have hcard_pos : (0 : ℝ) < (Fintype.card Word : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let rem_bd : ℝ :=
    (l : ℝ) ^ (2 / 3 : ℝ) -
      ((Real.exp ((l : ℝ) * r_mgf ^ 2 - t_mgf * b₀) / t_mgf) * (l : ℝ) ^ 104 +
        (b₀ + Real.exp ((l : ℝ) * r_mgf ^ 2 - t_mgf * b₀) / t_mgf) *
          ((Module.finrank ℚ K : ℝ) * (pr.R_sh + Real.log 2 + 7)))
  have hexp_le :
      (𝔼 ν : Word, (totalLoss (patternOfSlots pr.σ (actSlots slots)) k pr.e pr.D₁ pr.D₂ (l : ℝ) +
          (l : ℝ) ^ 200 * (Module.finrank ℚ K : ℝ) * pr.a.width (r_of ν) *
            rawSatErr pr.a (r_of ν) (Real.exp (-((Real.log (l : ℝ)) ^ 4))) +
          Real.exp (-(l : ℝ)) +
          (run ν).C.err / ((pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass))) ≤
      rem_bd := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_le_iff₀ hcard_pos]
    calc ∑ ν : Word, (totalLoss (patternOfSlots pr.σ (actSlots slots)) k pr.e pr.D₁ pr.D₂ (l : ℝ) +
          (l : ℝ) ^ 200 * (Module.finrank ℚ K : ℝ) * pr.a.width (r_of ν) *
            rawSatErr pr.a (r_of ν) (Real.exp (-((Real.log (l : ℝ)) ^ 4))) +
          Real.exp (-(l : ℝ)) +
          (run ν).C.err / ((pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass))
        ≤ ∑ _ν : Word, rem_bd := Finset.sum_le_sum fun ν _ => by dsimp only [rem_bd]; linarith only [hpt ν]
      _ = rem_bd * (Fintype.card Word : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  dsimp only [rem_bd] at hexp_le
  linarith only [hexp_le]

end CanonRunAndDiscrepancy

/-! ## Section 3 · Level Selection & Two-Flag Polarization (`thmC_selected_bases`) -/

section SelectedBases

variable {K : Type} [Field K] [NumberField K] [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K]
variable {tree : GateTree} {k r : ℕ} [NeZero (k + r)]
variable {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
variable {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
variable {h_star slack ε_tol : ℝ} {a_max l : ℕ}

/-- State for level selection (`lem_C5_selection`) at scale `l` on the constant full alphabet of
size `N_full = 2(k + r) + (k_x + 1)`. -/
structure SelState (K : Type) [Field K] [NumberField K] (l N_full : ℕ) where
  cand : Fin l → Fin (l ^ 2)
  M_fac : Fin l → Matrix (Fin N_full) (Fin N_full) (𝓞 K)
  h_p : Fin l → Fin N_full → ℝ

/-- Pure `Y₀` blank alphabet of size `k_x + 1` (for `hshift_Y0_bd` in `prop_C6_bases`). -/
def y0SelAlphabet (k k_x : ℕ) : TensorAlphabet k where
  Letter := Fin (k_x + 1)
  fintype := inferInstance
  nonempty := ⟨⟨0, Nat.succ_pos k_x⟩⟩
  sym := fun _ => 0
  isRes := fun _ => false
  res_sym := fun _ h => absurd h (by decide)

/-- Candidate index `c + 1 : Fin J` for `c : Fin (J - 1)` (definitionally equal to `PropC6`'s). -/
private def candIdx {J : ℕ} (c : Fin (J - 1)) : Fin J :=
  ⟨c.val + 1, Nat.lt_sub_iff_add_lt.mp c.isLt⟩

/-- Base candidate index `0 : Fin J` for `2 ≤ J` (definitionally equal to `PropC6`'s). -/
private def candBase {J : ℕ} (hJ_ge : 2 ≤ J) : Fin J :=
  ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hJ_ge⟩

omit [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K] in
/-- `subprogram ... g` only inspects `candidate` at levels `levelOf L ⟨i, _⟩` with `i < g`. -/
lemma subprogram_congr_cand_lt {Y : Type} [Fintype Y]
    {e L J M R : ℕ} {u v τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : LeafPath tree × Fin e → ℕ → Finset Band} {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (cand₁ cand₂ : Fin L → Fin J) (sym : Fin L → Fin (k + 1)) {g : ℕ} (hg : g ≤ L)
    (hagree : ∀ i : Fin g, cand₁ (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩) =
      cand₂ (levelOf L ⟨i.val, lt_of_lt_of_le i.isLt hg⟩)) :
    subprogram U leaf shift cand₁ sym g = subprogram U leaf shift cand₂ sym g := by
  induction g with
  | zero => rfl
  | succ m ih =>
    have hm : m < L := hg
    rw [subprogram_succ U leaf shift cand₁ sym hm, subprogram_succ U leaf shift cand₂ sym hm]
    congr 1
    · exact ih (Nat.le_of_succ_le hg) fun i => hagree ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    · congr 1
      have hlast := hagree ⟨m, Nat.lt_succ_self m⟩
      unfold atLevel
      simp only [hlast]

/-- Statement of `thmC_selected_bases` (factored out as a `def` to avoid `let`-abstraction issues
with `TensorAlphabet`-valued bindings inside `theorem` signatures). -/
private def thmCSelectedBasesStmt
    (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    [NeZero pr.a.q]
    (P : WindowPrice.System K) : Prop :=
    let N := (k + r) + (k + r)
    let k_x := if 0 < k then k else 1
    let N_full := N + (k_x + 1)
    let 𝒜_D := thmCAlphabetD k r
    let 𝒜_const : Fin l → TensorAlphabet k := fun _ => fullSelAlphabet 𝒜_D (Equiv.refl _) k_x
    let n_const : Fin l → ℕ := fun _ => N_full
    let ord_const : ∀ p : Fin l, Fin (n_const p) ≃ (𝒜_const p).Letter := fun _ => Equiv.refl _
    let D₀ : ℝ := thmCD0 pr
    let P_L (l_idx : Fin l) : ℕ := pr.D_prod ^ (l_idx.val + 1)
    ∃ (g₀ : ℕ) (hg₀ : g₀ < l) (x_sel : SelState K l N_full) (c_sel : Fin (l ^ 2 - 1)),
      (∀ p, IsUnit (x_sel.M_fac p).det) ∧
      (∀ p i a (ρ : K →+* ℂ), ‖ρ ((x_sel.M_fac p i a : 𝓞 K) : K)‖ ≤ thmCBH pr) ∧
      (∀ p, (∀ i, x_sel.h_p p i ≤ h_star) ∧ Antitone (x_sel.h_p p) ∧ ∀ i, 0 ≤ x_sel.h_p p i) ∧
      (∀ p : Fin l, g₀ ≤ p.val → x_sel.M_fac p = 1 ∧ x_sel.h_p p = 0) ∧
      let p_sel : Fin l := ⟨g₀, hg₀⟩
      let n_full := updateSize n_const p_sel N_full
      let 𝒜_full := updateAlph 𝒜_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x)
      let ord_full := updateOrd 𝒜_const n_const ord_const p_sel
        (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)
      let Word_full := ∀ p : Fin l, Fin (n_full p)
      let Rest := ∀ p : {p : Fin l // p ≠ p_sel}, Fin (n_const p.1)
      let pkt_full (ν : Word_full) :=
        let cand := Function.update x_sel.cand (levelOf l p_sel) (candIdx c_sel)
        finishAt (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
          (fun p => Real.log p.share) cand
          (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (ν (levelOf l j)))) (g₀ + 1))
          (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * (Finset.univ.filter fun p : Fin l =>
            (𝒜_full p).isRes (ord_full p (ν p)) = true).card))
      let embed_D (w : Fin N × Rest) : Word_full :=
        insWord n_const p_sel (finSumFinEquiv (.inl w.1)) w.2
      let arr_D := piMarkerState (fun w => pkt_full (embed_D w))
      let run_full (ν : Word_full) := thmC_canonRun pr (pkt_full ν)
        (exists_canonRun pr _
          ((Finset.card_filter_le _ _).trans (Finset.card_univ.trans (Fintype.card_fin l)).le)
          (g₀ + 1) hg₀
          (Function.update x_sel.cand (levelOf l p_sel) (candIdx c_sel))
          (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (ν (levelOf l j)))))
      let rb_D : TwoBand.Calibration.Period.Original arr_D.R pr.a.δ pr.ta
          (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) :=
        (family_of_runs fun w => run_full (embed_D w)).choose
      let M_D_full (M_D : Matrix (Fin N) (Fin N) (𝓞 K)) :
          Matrix (Fin N × Rest) (Fin N × Rest) (𝓞 K) :=
        Matrix.of fun w₁ w₂ => M_D w₁.1 w₂.1 * ∏ p : {p : Fin l // p ≠ p_sel}, x_sel.M_fac p.1 (w₁.2 p) (w₂.2 p)
      let d_rest (α : Rest) : ℝ :=
        (l : ℝ) ^ 6 + ∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (α p)
      let b_L (l_idx : Fin l) : ℝ :=
        (Module.finrank ℚ K : ℝ) * (pr.a.width (l ^ 100) - Real.log (P_L l_idx : ℝ)) -
          (Module.finrank ℚ K : ℝ) * D₀ *
            ∑ p ∈ Finset.univ.erase p_sel,
              (((Finset.univ.filter fun c : Fin (n_const p) => (𝒜_const p).isRes (ord_const p c) = true).card : ℝ) /
                (n_const p : ℝ))
      let p_b := N - k_x
      let e_d := Module.finrank ℚ K
      let b₀ := e_d * N + 1
      let D_max : ℝ := (N.factorial : ℝ) * pr.B_M ^ N
      let C_gs : ℝ := Real.sqrt N * pr.S_min⁻¹ * D_max ^ e_d
      let B_A : ℝ := Real.sqrt N * pr.B_M * pr.S_max
      let ε_gs : ℝ := C_gs * ((N : ℝ) * pr.C_K * B_A + Real.sqrt (k_x + 1) * (b₀ : ℝ)) / Real.exp ((l : ℝ) ^ 3)
      let u_step : ℝ := h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))
      let R_G : ℝ := (e_d : ℝ) * (pr.R_sh + Real.log 2 + 7)
      let err_sel : ℝ := 2 * (l : ℝ) ^ (-(1 / 4 : ℝ))
      let ε_up : ℝ := ((N + (k_x + 1) : ℕ) : ℝ) * err_sel
      let ε_pol : ℝ :=
        2 * (((p_b + (k_x + 1) : ℕ) : ℝ) * (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * u_step + u_step * R_G)) +
          (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) *
            (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * h_star) +
          h_star * (N : ℝ) * (10 * (e_d : ℝ) * Real.sqrt N * ε_gs) + ε_up
      ∀ (M_D : Matrix (Fin N) (Fin N) (𝓞 K)),
        IsUnit M_D.det → (∀ (ρ : K →+* ℂ) i j, ‖ρ (M_D i j : K)‖ ≤ pr.B_M) →
        ∀ (h' : Fin N → ℝ), ((∀ i, h' i ≤ h_star) ∧ Antitone h' ∧ ∀ i, 0 ≤ h' i) →
          let I_D (l_idx : Fin l) : ℝ :=
            (N : ℝ) *
              (matCost arr_D (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) rb_D P ((l : ℝ) ^ 300)
                  (M_D_full M_D) (P_L l_idx) ((l : ℝ) ^ 200) (fun w => d_rest w.2 + h' w.1) -
               matCost arr_D (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) rb_D P ((l : ℝ) ^ 300)
                  (M_D_full 1) (P_L l_idx) ((l : ℝ) ^ 200) (fun w => d_rest w.2))
          let Pi_D (l_idx : Fin l) : ℝ :=
            ∑ j : Fin N, h' j *
              (b_L l_idx + gammaJ M_D (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) j -
                factorPivotCount (actSlots slots) 𝒜_D (Equiv.refl _) true M_D j)
          |𝔼 l_idx : Fin l, (I_D l_idx - Pi_D l_idx)| ≤
            ((N + 1 : ℕ) : ℝ) * ε_pol + (N : ℝ) * ε_up

set_option maxHeartbeats 1600000 in
/-- Selected-level packet-system bundle produced by `lem_C5_selection` + `prop_C6_bases`. -/
private theorem thmC_selected_bases
    (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    [NeZero pr.a.q]
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (hh_star : 0 < h_star)
    (P : WindowPrice.System K) :
    thmCSelectedBasesStmt pr P := by
  unfold thmCSelectedBasesStmt
  intro N k_x N_full 𝒜_D 𝒜_const n_const ord_const D₀ P_L
  have hl4 : 4 ≤ l := le_trans (le_max_left 4 a_max) pr.hl_ge
  have hl_pos : 0 < l := by omega
  have _ : NeZero l := ⟨hl_pos.ne'⟩
  have hJ_ge2 : 2 ≤ l ^ 2 := by nlinarith only [hl4]
  have hG_ge4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl4
  have hG_pos : (0 : ℝ) < (l : ℝ) := by linarith only [hG_ge4]
  have hBH1 : 1 ≤ thmCBH pr := thmCBH_ge1 pr
  have hN_ge2 : 2 ≤ N := by
    have := NeZero.pos (k + r); dsimp only [N]; omega
  have hkx_pos : 0 < k_x := by dsimp only [k_x]; split_ifs <;> omega
  have hkx_lt_N : k_x < N := by
    have := NeZero.pos (k + r); dsimp only [k_x, N]; split_ifs <;> omega
  let p_b : ℕ := N - k_x
  have hkx_pb : k_x + p_b = N := by dsimp only [p_b]; omega
  have hpb_pos : 0 < p_b := by dsimp only [p_b]; omega
  have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have _ : Nonempty (Fin k_x) := ⟨⟨0, hkx_pos⟩⟩
  have _ : Nonempty (Fin p_b) := ⟨⟨0, hpb_pos⟩⟩
  have _ : ∀ p : Fin l, Nonempty (Fin (n_const p)) := fun _ => ⟨⟨0, by dsimp only [n_const, N_full]; omega⟩⟩
  let e_xd : Fin k_x ⊕ Fin p_b ≃ Fin N := finSumFinEquiv.trans (finCongr hkx_pb)
  have hkeep_blank : ∀ j : Fin p_b, 𝒜_D.sym (e_xd (.inr j)) = 0 := by
    intro j
    simp only [𝒜_D, thmCAlphabetD, e_xd, Equiv.trans_apply, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    refine dite_eq_right ?_
    dsimp only [k_x]; split_ifs <;> omega
  -- Step 1: Level selection via `lem_C5_selection` on `SelState K l N_full`!
  let Word := ∀ p : Fin l, Fin (n_const p)
  let symOf_c (ν : Word) (j : Fin l) : Fin (k + 1) :=
    (𝒜_const (levelOf l j)).sym (ord_const (levelOf l j) (ν (levelOf l j)))
  let r_of_c (ν : Word) : ℕ :=
    l ^ 100 - l ^ 2 * (Finset.univ.filter fun p : Fin l => (𝒜_const p).isRes (ord_const p (ν p)) = true).card
  let valid (g : ℕ) (x : SelState K l N_full) : Prop :=
    (∀ p, IsUnit (x.M_fac p).det) ∧
    (∀ p i a (ρ : K →+* ℂ), ‖ρ ((x.M_fac p i a : 𝓞 K) : K)‖ ≤ thmCBH pr) ∧
    (∀ p, (∀ i, x.h_p p i ≤ h_star) ∧ Antitone (x.h_p p) ∧ ∀ i, 0 ≤ x.h_p p i) ∧
    (∀ p : Fin l, g ≤ p.val → x.M_fac p = 1 ∧ x.h_p p = 0)
  let x₀ : SelState K l N_full := ⟨fun _ => ⟨0, by positivity⟩, fun _ => 1, fun _ _ => 0⟩
  have hx₀_valid : valid 0 x₀ := by
    refine ⟨fun _ => by simp only [x₀, Matrix.det_one, isUnit_one], fun _ i a ρ => ?_,
      fun _ => ⟨fun _ => hh_star.le, fun _ _ _ => le_rfl, fun _ => le_rfl⟩,
      fun _ _ => ⟨rfl, rfl⟩⟩
    change ‖ρ (((1 : Matrix (Fin N_full) (Fin N_full) (𝓞 K)) i a : 𝓞 K) : K)‖ ≤ thmCBH pr
    by_cases hia : i = a
    · subst hia; simp only [Matrix.one_apply_eq, map_one, norm_one]; exact hBH1
    · simp only [Matrix.one_apply_ne hia, map_zero, norm_zero]
      exact zero_le_one.trans hBH1
  let base (g : ℕ) (x : SelState K l N_full) (j : Fin (l ^ 2)) : SelState K l N_full :=
    if hg : g < l then
      ⟨Function.update x.cand (levelOf l ⟨g, hg⟩) j, x.M_fac, x.h_p⟩
    else x
  let extend (g : ℕ) (x : SelState K l N_full) (j : Fin (l ^ 2)) (y : SelState K l N_full) : Prop :=
    ∃ hg : g < l,
      y.cand = Function.update x.cand (levelOf l ⟨g, hg⟩) j ∧
      (∀ p : Fin l, p ≠ ⟨g, hg⟩ → y.M_fac p = x.M_fac p ∧ y.h_p p = x.h_p p) ∧
      IsUnit (y.M_fac ⟨g, hg⟩).det ∧
      (∀ i a (ρ : K →+* ℂ), ‖ρ ((y.M_fac ⟨g, hg⟩ i a : 𝓞 K) : K)‖ ≤ thmCBH pr) ∧
      ((∀ i, y.h_p ⟨g, hg⟩ i ≤ h_star) ∧ Antitone (y.h_p ⟨g, hg⟩) ∧ ∀ i, 0 ≤ y.h_p ⟨g, hg⟩ i)
  have hvalid_step : ∀ g < l, ∀ x, valid g x → ∀ j y, extend g x j y → valid (g + 1) y := by
    intro g hg x hx j y ⟨hg', _, hne, hdet_g, hbd_g, hh_g⟩
    refine ⟨fun p => ?_, fun p i a ρ => ?_, fun p => ?_, fun p hp => ?_⟩
    · by_cases hpg : p = ⟨g, hg'⟩
      · subst hpg; exact hdet_g
      · rw [(hne p hpg).1]; exact hx.1 p
    · by_cases hpg : p = ⟨g, hg'⟩
      · subst hpg; exact hbd_g i a ρ
      · rw [(hne p hpg).1]; exact hx.2.1 p i a ρ
    · by_cases hpg : p = ⟨g, hg'⟩
      · subst hpg; exact hh_g
      · rw [(hne p hpg).2]; exact hx.2.2.1 p
    · have hpg : p ≠ ⟨g, hg'⟩ := fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
      rw [(hne p hpg).1, (hne p hpg).2]
      exact hx.2.2.2 p (by omega)
  let discAvg (g : ℕ) (x : SelState K l N_full) : ℝ :=
    if hg : g ≤ l then
      let pkt (ν : Word) := finishAt
        (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
          (fun p => Real.log p.share) x.cand (symOf_c ν) g) (rawState pr.a pr.ta (r_of_c ν))
      let run (ν : Word) := thmC_canonRun pr (pkt ν)
        (exists_canonRun pr _ (Finset.card_filter_le _ _ |>.trans (by simp)) g hg x.cand (symOf_c ν))
      let arr := piMarkerState pkt
      let rb : TwoBand.Calibration.Period.Original arr.R pr.a.δ pr.ta (fun ν p d => (ν, p, d))
          (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) := (family_of_runs run).choose
      𝔼 l_idx : Fin l,
        (tensorCost arr (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) rb P ((l : ℝ) ^ 300)
            x.M_fac (P_L l_idx) ((l : ℝ) ^ 200) (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x.h_p p (ν p)) -
         predictedCost (actSlots slots) 𝒜_const n_const ord_const (fun p => decide (p.val < g))
            (pr.a.width (l ^ 100)) (Real.log (P_L l_idx : ℝ)) D₀ x.M_fac
            (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x.h_p p (ν p)))
    else 0
  have hdisc_at (g : ℕ) (hg : g ≤ l) (x : SelState K l N_full) (hx : valid g x) :
      |discAvg g x| ≤ (l : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp only [discAvg]
    rw [dite_eq_left hg]
    have hpt (l_idx : Fin l) :
        |tensorCost _ (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) _ P ((l : ℝ) ^ 300)
            x.M_fac (P_L l_idx) ((l : ℝ) ^ 200) (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x.h_p p (ν p)) -
         predictedCost (actSlots slots) 𝒜_const n_const ord_const (fun p => decide (p.val < g))
            (pr.a.width (l ^ 100)) (Real.log (P_L l_idx : ℝ)) D₀ x.M_fac
            (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x.h_p p (ν p))| ≤ (l : ℝ) ^ (2 / 3 : ℝ) :=
      thmC_discrepancy_at pr hdisj hh_star 𝒜_const n_const ord_const (fun _ => le_rfl) hg x.cand
        x.M_fac hx.1 hx.2.1 (by linarith only [show (0 : ℝ) ≤ (l : ℝ) ^ 6 by positivity])
        (by linarith only [show (0 : ℝ) ≤ (l : ℝ) ^ 6 by positivity])
        x.h_p (fun p => (hx.2.2.1 p).2.1) (fun p i => ⟨(hx.2.2.1 p).2.2 i, (hx.2.2.1 p).1 i⟩)
        (Nat.lt_add_right a_max l_idx.isLt) P
    have hcard_l : ((Finset.univ : Finset (Fin l)).card : ℝ) = (l : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [Finset.expect_eq_sum_div_card, hcard_l, abs_div,
      abs_of_pos hG_pos, div_le_iff₀ hG_pos]
    calc |∑ l_idx : Fin l, _| ≤ ∑ l_idx : Fin l, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l_idx : Fin l, (l : ℝ) ^ (2 / 3 : ℝ) := Finset.sum_le_sum fun l_idx _ => hpt l_idx
      _ = (l : ℝ) ^ (2 / 3 : ℝ) * (l : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hbas : ∀ g < l, ∀ x, valid g x → ∀ j,
      discAvg g x - (l : ℝ) ^ (-(1 / 4 : ℝ)) ≤ discAvg (g + 1) (base g x j) := by
    intro g hg x hx j
    have hg_le : g ≤ l := hg.le
    have hg1_le : g + 1 ≤ l := hg
    let x' := base g x j
    have hx'_eq : x' = ⟨Function.update x.cand (levelOf l ⟨g, hg⟩) j, x.M_fac, x.h_p⟩ := by
      dsimp only [x', base]; rw [dite_eq_left hg]
    have hx'_cand : x'.cand = Function.update x.cand (levelOf l ⟨g, hg⟩) j := by rw [hx'_eq]
    have hx'_M : x'.M_fac = x.M_fac := by rw [hx'_eq]
    have hx'_h : x'.h_p = x.h_p := by rw [hx'_eq]
    have hD_prod_pos : 0 < pr.D_prod := by rw [pr.hD_prod_eq]; exact Finset.prod_pos fun p _ => p.property.pos
    have hD_prod_dvd_step : pr.D_prod ∣ pr.D_step := by
      rw [pr.hD_step_eq]; split_ifs with h
      · exact dvd_rfl
      · have : pr.D_prod = 1 := by omega
        rw [this]; exact one_dvd _
    have hfac (l_idx : Fin l) : ∀ p ∈ (P_L l_idx).primeFactors, p ∣ pr.M_excl * pr.q_split.v.resPrime.val := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ pr.D_prod := hp_pr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
      exact (hp_dvd.trans (hD_prod_dvd_step.trans (by rw [pr.hM_excl_eq]; exact dvd_mul_right _ _))).trans
        (dvd_mul_right _ _)
    -- 1. `discAvg g x = discAvg g x'` since `subprogram ... g` ignores `cand` at `levelOf l ⟨g, hg⟩`!
    have hsub_agree (ν : Word) :
        subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
          (fun p => Real.log p.share) x.cand (symOf_c ν) g =
        subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
          (fun p => Real.log p.share) x'.cand (symOf_c ν) g := by
      refine subprogram_congr_cand_lt pr.U _ _ x.cand x'.cand (symOf_c ν) hg_le fun i => ?_
      have hne : levelOf l ⟨i.val, i.isLt.trans hg⟩ ≠ levelOf l ⟨g, hg⟩ := fun h => by
        have hfin := levelOf_involutive l ⟨i.val, i.isLt.trans hg⟩
        rw [h, levelOf_involutive l ⟨g, hg⟩] at hfin
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val hfin).symm
      rw [hx'_cand, Function.update_of_ne hne]
    -- 2. `predictedCost` at `g` and `g + 1` are IDENTICAL because `x.M_fac ⟨g, hg⟩ = 1`!
    have hpred_eq (l_idx : Fin l) :
        predictedCost (actSlots slots) 𝒜_const n_const ord_const (fun p => decide (p.val < g))
          (pr.a.width (l ^ 100)) (Real.log (P_L l_idx : ℝ)) D₀ x.M_fac
          (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x.h_p p (ν p)) =
        predictedCost (actSlots slots) 𝒜_const n_const ord_const (fun p => decide (p.val < g + 1))
          (pr.a.width (l ^ 100)) (Real.log (P_L l_idx : ℝ)) D₀ x.M_fac
          (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x.h_p p (ν p)) := by
      unfold predictedCost predictedWidth
      refine Finset.expect_congr rfl fun ν _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only
      by_cases hpg : p = ⟨g, hg⟩
      · subst hpg
        have hM1 : x.M_fac ⟨g, hg⟩ = 1 := (hx.2.2.2 ⟨g, hg⟩ le_rfl).1
        rw [hM1]
        have hf : decide ((⟨g, hg⟩ : Fin l).val < g) = false := decide_eq_false (Nat.lt_irrefl g)
        have ht : decide ((⟨g, hg⟩ : Fin l).val < g + 1) = true := decide_eq_true (Nat.lt_succ_self g)
        rw [hf, ht]
        exact (gammaJ_one_sub_pivot (actSlots slots) (𝒜_const ⟨g, hg⟩) (ord_const ⟨g, hg⟩) D₀ (ν ⟨g, hg⟩)).symm
      · have hdec : decide (p.val < g) = decide (p.val < g + 1) := by
          have hpne : p.val ≠ g := fun h => hpg (Fin.ext h)
          by_cases hlt : p.val < g
          · rw [decide_eq_true hlt, decide_eq_true (by omega)]
          · rw [decide_eq_false hlt, decide_eq_false (by omega)]
        rw [hdec]
    -- 3. `basal_extension_lower` at each `l_idx : Fin l`!
    dsimp only [discAvg]
    rw [dite_eq_left hg_le, dite_eq_left hg1_le]
    let pkt₀_x (ν : Word) := finishAt
      (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
        (fun p => Real.log p.share) x.cand (symOf_c ν) g) (rawState pr.a pr.ta (r_of_c ν))
    let pkt₀_x' (ν : Word) := finishAt
      (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
        (fun p => Real.log p.share) x'.cand (symOf_c ν) g) (rawState pr.a pr.ta (r_of_c ν))
    let pkt₁_x' (ν : Word) := finishAt
      (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
        (fun p => Real.log p.share) x'.cand (symOf_c ν) (g + 1)) (rawState pr.a pr.ta (r_of_c ν))
    let run₀_x (ν : Word) := thmC_canonRun pr (pkt₀_x ν)
      (exists_canonRun pr _ (Finset.card_filter_le _ _ |>.trans (by simp)) g hg_le x.cand (symOf_c ν))
    let run₀_x' (ν : Word) := thmC_canonRun pr (pkt₀_x' ν)
      (exists_canonRun pr _ (Finset.card_filter_le _ _ |>.trans (by simp)) g hg_le x'.cand (symOf_c ν))
    let run₁_x' (ν : Word) := thmC_canonRun pr (pkt₁_x' ν)
      (exists_canonRun pr _ (Finset.card_filter_le _ _ |>.trans (by simp)) (g + 1) hg1_le x'.cand (symOf_c ν))
    let rb₀_x : TwoBand.Calibration.Period.Original (piMarkerState pkt₀_x).R pr.a.δ pr.ta
        (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) := (family_of_runs run₀_x).choose
    let rb₀_x' : TwoBand.Calibration.Period.Original (piMarkerState pkt₀_x').R pr.a.δ pr.ta
        (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) := (family_of_runs run₀_x').choose
    let rb₁_x' : TwoBand.Calibration.Period.Original (piMarkerState pkt₁_x').R pr.a.δ pr.ta
        (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) := (family_of_runs run₁_x').choose
    have hpt (l_idx : Fin l) :
        (tensorCost (piMarkerState pkt₀_x) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
            rb₀_x P ((l : ℝ) ^ 300)
            x.M_fac (P_L l_idx) ((l : ℝ) ^ 200) (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x.h_p p (ν p)) -
         predictedCost (actSlots slots) 𝒜_const n_const ord_const (fun p => decide (p.val < g))
            (pr.a.width (l ^ 100)) (Real.log (P_L l_idx : ℝ)) D₀ x.M_fac
            (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x.h_p p (ν p))) - (l : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (tensorCost (piMarkerState pkt₁_x') (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
            rb₁_x' P ((l : ℝ) ^ 300)
            x'.M_fac (P_L l_idx) ((l : ℝ) ^ 200) (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x'.h_p p (ν p)) -
         predictedCost (actSlots slots) 𝒜_const n_const ord_const (fun p => decide (p.val < g + 1))
            (pr.a.width (l ^ 100)) (Real.log (P_L l_idx : ℝ)) D₀ x'.M_fac
            (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x'.h_p p (ν p))) := by
      have htc_eq :
          tensorCost (piMarkerState pkt₀_x) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
              rb₀_x P ((l : ℝ) ^ 300) x.M_fac (P_L l_idx) ((l : ℝ) ^ 200)
              (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x.h_p p (ν p)) =
          tensorCost (piMarkerState pkt₀_x') (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
              rb₀_x' P ((l : ℝ) ^ 300) x'.M_fac (P_L l_idx) ((l : ℝ) ^ 200)
              (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x'.h_p p (ν p)) := by
        rw [← matCost_eq_tensorCost, ← matCost_eq_tensorCost]
        exact matCost_reindex_equiv (Equiv.refl Word) pkt₀_x pkt₀_x'
          (fun ν => by dsimp only [pkt₀_x, pkt₀_x']; rw [hsub_agree ν]; rfl)
          (fun _ => pr.a.S.M) (fun _ => pr.a.S.M) (fun _ => rfl)
          run₀_x run₀_x'
          (fun ν => thmC_canonRun_heq pr _ _ (by dsimp only [pkt₀_x, pkt₀_x']; rw [hsub_agree ν]; rfl))
          (tensorMat x.M_fac) (tensorMat x'.M_fac) (fun _ _ => by rw [hx'_M]; rfl) P (P_L l_idx) ((l : ℝ) ^ 200)
          _ _ (fun _ => by rw [hx'_h]; rfl)
      have hbel := basal_extension_lower (actSlots slots) pr.U pr.hPB pr.hSR pr.hD₁_eq pr.hD₂_eq
        pr.hM_excl_pos (by rw [pr.hbad_eq]; exact Finset.subset_insert _ _)
        pr.q_split.v.resPrime.property (by rw [pr.hbad_eq]; exact Finset.mem_insert_self _ _)
        pr.hq_gt_R pr.hshift pr.a pr.ta 𝒜_const n_const ord_const (l ^ 100) (l ^ 2) g hg
        (fun ν => pr.ha_H0 _ (Nat.sub_le _ _))
        x'.cand x'.M_fac (by rw [hx'_M]; exact (hx.2.2.2 ⟨g, hg⟩ le_rfl).1)
        run₀_x' run₁_x' (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x'.h_p p (ν p))
        (T_P := (l : ℝ) ^ 200)
        (fun ν => by
          rw [hx'_h]
          have hsum : (∑ p : Fin l, x.h_p p (ν p)) ≤ (l : ℝ) * h_star :=
            (Finset.sum_le_sum fun p _ => (hx.2.2.1 p).1 (ν p)).trans_eq
              (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
          have hG6 : (0 : ℝ) ≤ (l : ℝ) ^ 6 := by positivity
          have hb0 : (0 : ℝ) ≤ h_star * Real.sqrt (l : ℝ) * (Real.log (l : ℝ)) ^ 2 := by positivity
          linarith only [hsum, hG6, hb0, pr.hD_base_hi])
        (pow_le_pow_right₀ (by linarith only [hG_ge4]) (by norm_num))
        (pow_pos hD_prod_pos _) (hfac l_idx) P
      have herr_le :
          totalLoss (patternOfSlots pr.σ (actSlots slots)) k pr.e pr.D₁ pr.D₂ (l : ℝ) +
            Real.exp (-(l : ℝ)) +
            (𝔼 ν : Word, ((run₀_x' ν).C.err + (run₁_x' ν).C.err) /
              ((pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass)) ≤
          (l : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hrun_avg :
            (𝔼 ν : Word, ((run₀_x' ν).C.err + (run₁_x' ν).C.err) /
              ((pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass)) ≤
            2 * Real.exp (-((Real.log (l : ℝ)) ^ 4)) := by
          have hcard_pos : (0 : ℝ) < (Fintype.card Word : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_le_iff₀ hcard_pos]
          calc ∑ ν : Word, ((run₀_x' ν).C.err + (run₁_x' ν).C.err) /
                ((pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass)
              ≤ ∑ _ν : Word, (2 * Real.exp (-((Real.log (l : ℝ)) ^ 4))) :=
                Finset.sum_le_sum fun ν _ => by
                  rw [add_div]
                  have h0 := (thmC_canonRun_spec pr (pkt₀_x' ν)
                    (exists_canonRun pr _ (Finset.card_filter_le _ _ |>.trans (by simp)) g hg_le x'.cand (symOf_c ν))).1
                  have h1 := (thmC_canonRun_spec pr (pkt₁_x' ν)
                    (exists_canonRun pr _ (Finset.card_filter_le _ _ |>.trans (by simp)) (g + 1) hg1_le x'.cand (symOf_c ν))).1
                  dsimp only [run₀_x', run₁_x']
                  linarith only [h0, h1]
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        linarith only [hrun_avg, pr.hδ_bas_le, show (0 : ℝ) ≤ (l : ℝ) ^ (-(1 / 4 : ℝ)) by positivity]
      rw [htc_eq, hpred_eq l_idx, ← hx'_M, ← hx'_h]
      have hbel' :
          tensorCost (piMarkerState pkt₀_x') (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
              rb₀_x' P ((l : ℝ) ^ 300) x'.M_fac (P_L l_idx) ((l : ℝ) ^ 200)
              (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x'.h_p p (ν p)) -
          (totalLoss (patternOfSlots pr.σ (actSlots slots)) k pr.e pr.D₁ pr.D₂ (l : ℝ) +
            Real.exp (-(l : ℝ)) +
            (𝔼 ν : Word, ((run₀_x' ν).C.err + (run₁_x' ν).C.err) /
              ((pr.a.q : ℝ) * (sectorAt (Real.exp (-((Real.log (l : ℝ)) ^ 4))) 0).mass))) ≤
          tensorCost (piMarkerState pkt₁_x') (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
              rb₁_x' P ((l : ℝ) ^ 300) x'.M_fac (P_L l_idx) ((l : ℝ) ^ 200)
              (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, x'.h_p p (ν p)) := hbel
      linarith only [hbel', herr_le]
    have hcard_pos : (0 : ℝ) < (l : ℝ) := hG_pos
    have hcard_l : ((Finset.univ : Finset (Fin l)).card : ℝ) = (l : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, hcard_l]
    have hsum := Finset.sum_le_sum fun l_idx (_ : l_idx ∈ Finset.univ) => hpt l_idx
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hcard_pos.le
    rw [sub_div, mul_div_cancel_left₀ _ hcard_pos.ne'] at hdiv
    exact hdiv
  obtain ⟨g₀, hg₀, x_sel, hx_valid, hsel_win⟩ :=
    lem_C5_selection extend base discAvg x₀ valid hx₀_valid hvalid_step
      (hdisc_at 0 (Nat.zero_le l) x₀ hx₀_valid)
      (fun x hx => hdisc_at l le_rfl x hx)
      pr.hgap_sel hbas
  -- Step 2: Apply `prop_C6_bases` at the selected stage `g₀`!
  let p_sel : Fin l := ⟨g₀, hg₀⟩
  let Rest := ∀ p : {p : Fin l // p ≠ p_sel}, Fin (n_const p.1)
  let d_rest (α : Rest) : ℝ := (l : ℝ) ^ 6 + ∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (α p)
  have hd_rest_nn (α : Rest) : 0 ≤ d_rest α :=
    add_nonneg (by positivity) (Finset.sum_nonneg fun p _ => (hx_valid.2.2.1 p.1).2.2 (α p))
  have hd_rest_anti : ∀ α₁ α₂ : Rest, (∀ p, α₁ p ≤ α₂ p) → d_rest α₂ ≤ d_rest α₁ := fun α₁ α₂ hle =>
    add_le_add le_rfl (Finset.sum_le_sum fun p _ => (hx_valid.2.2.1 p.1).2.1 (hle p))
  have hd_rest_H (α : Rest) : d_rest α + h_star ≤ (l : ℝ) ^ 200 := by
    have hsum : (∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (α p)) + h_star ≤ (l : ℝ) * h_star := by
      have h1 : (∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (α p)) ≤
          ((Fintype.card {p : Fin l // p ≠ p_sel} : ℕ) : ℝ) * h_star := by
        calc ∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (α p)
            ≤ ∑ _p : {p : Fin l // p ≠ p_sel}, h_star := Finset.sum_le_sum fun p _ => (hx_valid.2.2.1 p.1).1 (α p)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : Fintype.card {p : Fin l // p ≠ p_sel} + 1 = l := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        omega
      have hc : ((Fintype.card {p : Fin l // p ≠ p_sel} : ℕ) : ℝ) + 1 = (l : ℝ) := by exact_mod_cast hcard
      have hc' : ((Fintype.card {p : Fin l // p ≠ p_sel} : ℕ) : ℝ) * h_star + h_star = (l : ℝ) * h_star := by
        rw [← hc]; ring
      linarith only [h1, hc']
    have hG6 : (0 : ℝ) ≤ (l : ℝ) ^ 6 := by positivity
    have hb0 : (0 : ℝ) ≤ h_star * Real.sqrt (l : ℝ) * (Real.log (l : ℝ)) ^ 2 := by positivity
    dsimp only [d_rest]
    linarith only [hsum, hG6, hb0, pr.hD_base_hi]
  have hD_prod_pos : 0 < pr.D_prod := by rw [pr.hD_prod_eq]; exact Finset.prod_pos fun p _ => p.property.pos
  let n_full := updateSize n_const p_sel N_full
  let 𝒜_full := updateAlph 𝒜_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x)
  let ord_full := updateOrd 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)
  let n_U := updateSize n_const p_sel (p_b + (k_x + 1))
  let 𝒜_U := updateAlph 𝒜_const p_sel (uSelAlphabet 𝒜_D (Equiv.refl _) e_xd hkeep_blank)
  let ord_U := updateOrd 𝒜_const n_const ord_const p_sel
    (uSelAlphabet 𝒜_D (Equiv.refl _) e_xd hkeep_blank) (Equiv.refl _)
  let pkt_full (c : Fin (l ^ 2 - 1)) (ν : ∀ p : Fin l, Fin (n_full p)) :=
    finishAt (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
      (fun p => Real.log p.share) (Function.update x_sel.cand (levelOf l p_sel) (candIdx c))
      (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (ν (levelOf l j)))) (g₀ + 1))
      (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * (Finset.univ.filter fun p : Fin l =>
        (𝒜_full p).isRes (ord_full p (ν p)) = true).card))
  let pkt_U (ν : ∀ p : Fin l, Fin (n_U p)) :=
    finishAt (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
      (fun p => Real.log p.share) (Function.update x_sel.cand (levelOf l p_sel) (candBase hJ_ge2))
      (fun j => (𝒜_U (levelOf l j)).sym (ord_U (levelOf l j) (ν (levelOf l j)))) (g₀ + 1))
      (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * (Finset.univ.filter fun p : Fin l =>
        (𝒜_U p).isRes (ord_U p (ν p)) = true).card))
  let run_full (c : Fin (l ^ 2 - 1)) (ν : ∀ p : Fin l, Fin (n_full p)) :=
    thmC_canonRun pr (pkt_full c ν)
      (exists_canonRun pr _
        ((Finset.card_filter_le (Finset.univ : Finset (Fin l)) _).trans (Finset.card_univ.trans (Fintype.card_fin l)).le)
        (g₀ + 1) hg₀
        (Function.update x_sel.cand (levelOf l p_sel) (candIdx c))
        (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (ν (levelOf l j)))))
  let run_U (ν : ∀ p : Fin l, Fin (n_U p)) :=
    thmC_canonRun pr (pkt_U ν)
      (exists_canonRun pr _
        ((Finset.card_filter_le (Finset.univ : Finset (Fin l)) _).trans (Finset.card_univ.trans (Fintype.card_fin l)).le)
        (g₀ + 1) hg₀
        (Function.update x_sel.cand (levelOf l p_sel) (candBase hJ_ge2))
        (fun j => (𝒜_U (levelOf l j)).sym (ord_U (levelOf l j) (ν (levelOf l j)))))
  -- Agreement `hrun_agree` via `finishAt_blank_eq_of_cand` + `thmC_canonRun_heq`!
  have hrun_agree : ∀ (c : Fin (l ^ 2 - 1)) (ν_U : ∀ p : Fin l, Fin (n_U p)),
      HEq (run_full c ((wordFullSplitEquiv n_const p_sel e_xd).symm (.inr ν_U))) (run_U ν_U) := by
    intro c ν_U
    refine thmC_canonRun_heq pr _ _ ?_
    let e_sp := wordFullSplitEquiv n_const p_sel e_xd
    let cSelF : Fin (n_full p_sel) ≃ Fin (N + (k_x + 1)) := finCongr (by simp [n_full, updateSize, N_full])
    let cSelU : Fin (n_U p_sel) ≃ Fin (p_b + (k_x + 1)) := finCongr (by simp [n_U, updateSize])
    have h_full_sel :
        cSelF (e_sp.symm (.inr ν_U) p_sel) =
          match finSumFinEquiv.symm (cSelU (ν_U p_sel)) with
          | .inl j => finSumFinEquiv (.inl (e_xd (.inr j)))
          | .inr r => finSumFinEquiv (.inr r) := by
      dsimp only [e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk, cSelF, cSelU]
      simp only [↓reduceDIte, Equiv.apply_symm_apply]
      cases hs : finSumFinEquiv.symm ((finCongr (by simp [updateSize]) :
          Fin (updateSize n_const p_sel (p_b + (k_x + 1)) p_sel) ≃ Fin (p_b + (k_x + 1))) (ν_U p_sel)) with
      | inl j =>
        have h2 := finSumFinEquiv.symm_apply_eq.mp hs
        rw [h2]; simp [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumAssoc_symm_apply_inr_inl]
      | inr r =>
        have h2 := finSumFinEquiv.symm_apply_eq.mp hs
        rw [h2]; simp [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumAssoc_symm_apply_inr_inr]
    have hsym_eq : ∀ j : Fin l,
        (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (e_sp.symm (.inr ν_U) (levelOf l j))) =
        (𝒜_U (levelOf l j)).sym (ord_U (levelOf l j) (ν_U (levelOf l j))) := by
      intro j; generalize levelOf l j = p
      by_cases hp : p = p_sel
      · subst hp
        have hL := updateAlph_sym_self 𝒜_const n_const ord_const p_sel
          (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) (e_sp.symm (.inr ν_U) p_sel)
        have hR := updateAlph_sym_self 𝒜_const n_const ord_const p_sel
          (uSelAlphabet 𝒜_D (Equiv.refl _) e_xd hkeep_blank) (Equiv.refl _) (ν_U p_sel)
        refine hL.trans (Eq.trans ?_ hR.symm)
        change (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).sym (cSelF (e_sp.symm (.inr ν_U) p_sel)) =
          (uSelAlphabet 𝒜_D (Equiv.refl _) e_xd hkeep_blank).sym (cSelU (ν_U p_sel))
        rw [h_full_sel]
        cases finSumFinEquiv.symm (cSelU (ν_U p_sel)) with
        | inl j =>
          dsimp only [fullSelAlphabet, uSelAlphabet, Equiv.refl_apply]
          rw [finSumFinEquiv.symm_apply_apply]
          exact hkeep_blank j
        | inr r =>
          dsimp only [fullSelAlphabet, uSelAlphabet, Equiv.refl_apply]
          rw [finSumFinEquiv.symm_apply_apply]
      · have hL := updateAlph_sym_ne 𝒜_const n_const ord_const p_sel
          (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp (e_sp.symm (.inr ν_U) p)
        have hR := updateAlph_sym_ne 𝒜_const n_const ord_const p_sel
          (uSelAlphabet 𝒜_D (Equiv.refl _) e_xd hkeep_blank) (Equiv.refl _) hp (ν_U p)
        refine hL.trans (Eq.trans ?_ hR.symm)
        congr 2; apply Fin.ext
        dsimp only [e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk]
        simp [hp, finCongr, Fin.val_cast]
    have hres_eq : ∀ p : Fin l,
        (𝒜_full p).isRes (ord_full p (e_sp.symm (.inr ν_U) p)) =
        (𝒜_U p).isRes (ord_U p (ν_U p)) := by
      intro p
      by_cases hp : p = p_sel
      · subst hp
        have hL := updateAlph_isRes_self 𝒜_const n_const ord_const p_sel
          (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) (e_sp.symm (.inr ν_U) p_sel)
        have hR := updateAlph_isRes_self 𝒜_const n_const ord_const p_sel
          (uSelAlphabet 𝒜_D (Equiv.refl _) e_xd hkeep_blank) (Equiv.refl _) (ν_U p_sel)
        refine hL.trans (Eq.trans ?_ hR.symm)
        change (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).isRes (cSelF (e_sp.symm (.inr ν_U) p_sel)) =
          (uSelAlphabet 𝒜_D (Equiv.refl _) e_xd hkeep_blank).isRes (cSelU (ν_U p_sel))
        rw [h_full_sel]
        dsimp only [fullSelAlphabet, uSelAlphabet]
        cases finSumFinEquiv.symm (cSelU (ν_U p_sel)) with
        | inl j => rw [finSumFinEquiv.symm_apply_apply]
        | inr r => rw [finSumFinEquiv.symm_apply_apply]
      · have hL := updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel
          (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp (e_sp.symm (.inr ν_U) p)
        have hR := updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel
          (uSelAlphabet 𝒜_D (Equiv.refl _) e_xd hkeep_blank) (Equiv.refl _) hp (ν_U p)
        refine hL.trans (Eq.trans ?_ hR.symm)
        congr 2; apply Fin.ext
        dsimp only [e_sp, wordFullSplitEquiv, Equiv.coe_fn_symm_mk]
        simp [hp, finCongr, Fin.val_cast]
    have hcard_eq :
        (Finset.univ.filter fun p : Fin l => (𝒜_full p).isRes (ord_full p (e_sp.symm (.inr ν_U) p)) = true).card =
        (Finset.univ.filter fun p : Fin l => (𝒜_U p).isRes (ord_U p (ν_U p)) = true).card :=
      congrArg Finset.card (Finset.filter_congr fun p _ => by rw [hres_eq p])
    dsimp only [pkt_full, pkt_U]
    rw [show (fun j : Fin l => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (e_sp.symm (.inr ν_U) (levelOf l j)))) =
        (fun j : Fin l => (𝒜_U (levelOf l j)).sym (ord_U (levelOf l j) (ν_U (levelOf l j)))) from funext hsym_eq,
      hcard_eq]
    refine finishAt_blank_eq_of_cand pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
      (fun p => Real.log p.share) _ _ _ hg₀ ?_ ?_ (rawState pr.a pr.ta _)
    · intro i
      have hne : levelOf l ⟨i.val, i.isLt.trans hg₀⟩ ≠ levelOf l p_sel := fun h => by
        have hfin := levelOf_involutive l ⟨i.val, i.isLt.trans hg₀⟩
        rw [h, levelOf_involutive l p_sel] at hfin
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val hfin).symm
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    · rw [levelOf_involutive l p_sel]
      exact (updateAlph_sym_self 𝒜_const n_const ord_const p_sel
        (uSelAlphabet 𝒜_D (Equiv.refl _) e_xd hkeep_blank) (Equiv.refl _) (ν_U p_sel)).trans
        (uSelAlphabet_sym_eq ..)
  -- `hpolFacU_bd`: entry bound & det on `polFacU` and `polFacFull ... 1`
  have hpolU_det : ∀ p : Fin l, IsUnit (polFacU (p_b := p_b) (k_x := k_x) n_const p_sel x_sel.M_fac p).det := by
    intro p; unfold polFacU; by_cases hp : p = p_sel
    · subst hp; simp
    · simp only [hp, ↓reduceDIte]
      have h1 := hx_valid.1 p
      simpa only [Matrix.det_reindex_self] using h1
  have hpolU_bd : ∀ p i a (ρ : K →+* ℂ),
      ‖ρ ((polFacU (p_b := p_b) (k_x := k_x) n_const p_sel x_sel.M_fac p i a : 𝓞 K) : K)‖ ≤ thmCBH pr := by
    intro p i a ρ; unfold polFacU; by_cases hp : p = p_sel
    · subst hp; simp only [↓reduceDIte, Matrix.one_apply]
      split_ifs
      · simp only [map_one, norm_one]; exact hBH1
      · simp only [map_zero, norm_zero]; exact zero_le_one.trans hBH1
    · simp only [hp, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact hx_valid.2.1 p _ _ ρ
  -- Helper: `e_full_const : (∀ p, Fin (n_full p)) ≃ Word`
  have hn_full_eq (p : Fin l) : n_full p = n_const p := by
    dsimp only [n_full, updateSize]
    by_cases hp : p = p_sel
    · subst hp; rw [Function.update_self]
    · rw [Function.update_of_ne hp]
  have h𝒜_full_eq : 𝒜_full = 𝒜_const := by
    dsimp only [𝒜_full, updateAlph]; exact Function.update_eq_self p_sel 𝒜_const
  let e_fc : (∀ p : Fin l, Fin (n_full p)) ≃ Word :=
    Equiv.piCongrRight fun p => finCongr (hn_full_eq p)
  have hfc_sym (ν : ∀ p : Fin l, Fin (n_full p)) (p : Fin l) :
      (𝒜_full p).sym (ord_full p (ν p)) = (𝒜_const p).sym (ord_const p (e_fc ν p)) := by
    by_cases hp : p = p_sel
    · subst hp
      exact (updateAlph_sym_self 𝒜_const n_const ord_const p_sel
        (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) (ν p_sel)).trans rfl
    · exact (updateAlph_sym_ne 𝒜_const n_const ord_const p_sel
        (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp (ν p)).trans rfl
  have hfc_res (ν : ∀ p : Fin l, Fin (n_full p)) (p : Fin l) :
      (𝒜_full p).isRes (ord_full p (ν p)) = (𝒜_const p).isRes (ord_const p (e_fc ν p)) := by
    by_cases hp : p = p_sel
    · subst hp
      exact (updateAlph_isRes_self 𝒜_const n_const ord_const p_sel
        (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) (ν p_sel)).trans rfl
    · exact (updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel
        (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp (ν p)).trans rfl
  -- Call `prop_C6_bases`!
  have hc6 := prop_C6_bases (L_star := l) (actSlots slots) (actSlots_disj slots hdisj) pr.U
    pr.he_eq hl_pos hJ_ge2
    (by
      have hlog1 : (1 : ℝ) ≤ Real.log (l : ℝ) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (l : ℝ) := Real.log_le_log (Real.exp_pos 1) ((Real.exp_one_lt_d9.le).trans (by linarith only [hG_ge4]))
      exact mul_pos (by positivity) (by positivity))
    pr.hW_lt pr.hdiscr pr.hε_tree pr.a pr.ta 𝒜_const n_const ord_const
    (l ^ 100) (l ^ 2)
    (by
      have hl1 : 1 ≤ l := by omega
      have : l ^ 2 * l = l ^ 3 := by ring
      rw [this]; exact Nat.pow_le_pow_right hl1 (by norm_num))
    hg₀ x_sel.cand 𝒜_D (Equiv.refl _) e_xd hkeep_blank
    x_sel.M_fac hx_valid.1 hBH1 hx_valid.2.1
    (fun _ => pr.hcramer_H)
    (by
      have hle : (((p_b + (k_x + 1)).factorial : ℝ) * thmCBH pr ^ (p_b + (k_x + 1))) ≤
          (N_full.factorial : ℝ) * thmCBH pr ^ N_full :=
        mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le (by dsimp only [N_full, p_b]; omega)))
          (pow_le_pow_right₀ hBH1 (by dsimp only [N_full, p_b]; omega)) (by positivity) (Nat.cast_nonneg _)
      exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hle _) pr.hcramer_H)
    pr.hC_K1 (thmC_BM_ge1 pr) (thmC_Smin_pos pr) (thmC_Smax_ge1 pr)
    (Real.one_le_exp (by positivity)) hh_star
    (fun j => thmC_factorScale_bounds pr 𝒜_D (Equiv.refl _) true j)
    pr.Q_pr pr.hQ_inj pr.hQ_split pr.hQ_ne_sweep pr.hQ_bd pr.hQ_large
    pr.hrev pr.hsmall_gs pr.hcramer_V
    d_rest hd_rest_nn hd_rest_anti hd_rest_H
    (pow_le_pow_right₀ (by linarith only [hG_ge4]) (by norm_num))
    pr.hTP_top P_L (fun _ => pow_pos hD_prod_pos _)
    (fun l_idx => pr.hPL_ps l_idx.val (Nat.lt_add_right a_max l_idx.isLt))
    (fun l_idx c j => pr.hPL_Q l_idx.val (Nat.lt_add_right a_max l_idx.isLt) c j)
    run_full run_U hrun_agree
    (fun ν z k_q ρ => (thmC_canonRun_spec pr _ _).2 _
      ((Finset.card_filter_le (Finset.univ : Finset (Fin l)) _).trans (Finset.card_univ.trans (Fintype.card_fin l)).le)
      (g₀ + 1) hg₀ _ _ rfl z k_q ρ)
    (fun l_idx ν ρ => thmC_dom_fresh_bound pr 𝒜_U n_U ord_U
      (fun p => by
        dsimp only [n_U, updateSize]; by_cases hp : p = p_sel
        · subst hp; rw [Function.update_self]; dsimp only [p_b]; omega
        · rw [Function.update_of_ne hp])
      (g₀ + 1) (polFacU (p_b := p_b) (k_x := k_x) n_const p_sel x_sel.M_fac)
      hpolU_det hpolU_bd (Nat.lt_add_right a_max l_idx.isLt) ν ρ)
    P (A_G := (l : ℝ) ^ (2 / 3 : ℝ)) (D_base := (l : ℝ) ^ 6) (err_sel := 2 * (l : ℝ) ^ (-(1 / 4 : ℝ)))
    -- (a) `hsel_upper` from `hsel_win`!
    (by
      dsimp only
      intro c M_sel hdet_sel hbd_sel h_sel hh_sel
      let y : SelState K l N_full :=
        ⟨Function.update x_sel.cand (levelOf l p_sel) (candIdx c),
          Function.update x_sel.M_fac p_sel M_sel,
          Function.update x_sel.h_p p_sel h_sel⟩
      have hext : extend g₀ x_sel (candIdx c) y :=
        ⟨hg₀, rfl, fun p hp => ⟨Function.update_of_ne hp _ _, Function.update_of_ne hp _ _⟩,
          by dsimp only [y]; rw [Function.update_self]; exact hdet_sel,
          fun i a ρ => by dsimp only [y]; rw [Function.update_self]; exact hbd_sel ρ i a,
          by dsimp only [y]; rw [Function.update_self]; exact hh_sel⟩
      have hwin := hsel_win (candIdx c) y hext
      have hbase_eq : base g₀ x_sel (candIdx c) =
          ⟨Function.update x_sel.cand (levelOf l p_sel) (candIdx c),
            Function.update x_sel.M_fac p_sel 1,
            Function.update x_sel.h_p p_sel 0⟩ := by
        dsimp only [base]; rw [dite_eq_left hg₀]
        congr 1
        · exact (Function.update_eq_self_iff.mpr (hx_valid.2.2.2 p_sel le_rfl).1.symm).symm
        · exact (Function.update_eq_self_iff.mpr (hx_valid.2.2.2 p_sel le_rfl).2.symm).symm
      -- Show `discAvg (g₀ + 1) ⟨cand, update M_fac p_sel M', update h_p p_sel h'⟩` equals the LHS/RHS!
      have hmatch (M' : Matrix (Fin N_full) (Fin N_full) (𝓞 K)) (h' : Fin N_full → ℝ) :
          let z : SelState K l N_full :=
            ⟨Function.update x_sel.cand (levelOf l p_sel) (candIdx c),
              Function.update x_sel.M_fac p_sel M',
              Function.update x_sel.h_p p_sel h'⟩
          discAvg (g₀ + 1) z =
          𝔼 l_idx : Fin l,
            (tensorCost (piMarkerState (pkt_full c)) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
                (family_of_runs (run_full c)).choose P ((l : ℝ) ^ 300)
                (polFacFull n_const p_sel x_sel.M_fac M') (P_L l_idx) ((l : ℝ) ^ 200)
                (fun ν => d_rest (polRestOf n_const p_sel ν) + h' (polSelOf n_const p_sel ν)) -
             predictedCost (actSlots slots) 𝒜_full n_full ord_full (fun p => decide (p.val < g₀ + 1))
                (pr.a.width (l ^ 100)) (Real.log (P_L l_idx : ℝ)) D₀
                (polFacFull n_const p_sel x_sel.M_fac M')
                (fun ν => d_rest (polRestOf n_const p_sel ν) + h' (polSelOf n_const p_sel ν))) := by
        intro z
        dsimp only [discAvg]; rw [dite_eq_left (show g₀ + 1 ≤ l from hg₀)]
        refine Finset.expect_congr rfl fun l_idx _ => congrArg₂ (· - ·) ?_ ?_
        · let pkt_z (ν : Word) := finishAt
            (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
              (fun p => Real.log p.share) z.cand (symOf_c ν) (g₀ + 1)) (rawState pr.a pr.ta (r_of_c ν))
          let run_z (ν : Word) := thmC_canonRun pr (pkt_z ν)
            (exists_canonRun pr _ (Finset.card_filter_le _ _ |>.trans (by simp)) (g₀ + 1) hg₀ z.cand (symOf_c ν))
          let rb_z : TwoBand.Calibration.Period.Original (piMarkerState pkt_z).R pr.a.δ pr.ta
              (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) := (family_of_runs run_z).choose
          let rb_fc : TwoBand.Calibration.Period.Original (piMarkerState (pkt_full c)).R pr.a.δ pr.ta
              (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) := (family_of_runs (run_full c)).choose
          change tensorCost (piMarkerState pkt_z) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
              rb_z P ((l : ℝ) ^ 300) z.M_fac (P_L l_idx) ((l : ℝ) ^ 200)
              (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, z.h_p p (ν p)) =
            tensorCost (piMarkerState (pkt_full c)) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
              rb_fc P ((l : ℝ) ^ 300) (polFacFull n_const p_sel x_sel.M_fac M') (P_L l_idx) ((l : ℝ) ^ 200)
              (fun ν => d_rest (polRestOf n_const p_sel ν) + h' (polSelOf n_const p_sel ν))
          rw [← matCost_eq_tensorCost, ← matCost_eq_tensorCost]
          refine (matCost_reindex_equiv e_fc (pkt_full c) pkt_z (fun ν => ?_) (fun _ => pr.a.S.M) (fun _ => pr.a.S.M)
            (fun _ => rfl) (run_full c) run_z
            (fun ν => thmC_canonRun_heq pr _ _ ?_)
            (tensorMat (polFacFull n_const p_sel x_sel.M_fac M')) (tensorMat z.M_fac)
            (fun ν₁ ν₂ => ?_) P (P_L l_idx) ((l : ℝ) ^ 200) _ _ (fun ν => ?_)).symm
          · have h1 : (fun j : Fin l => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (ν (levelOf l j)))) =
                symOf_c (e_fc ν) := funext fun j => hfc_sym ν (levelOf l j)
            have h2 : (Finset.univ.filter fun p : Fin l => (𝒜_full p).isRes (ord_full p (ν p)) = true).card =
                (Finset.univ.filter fun p : Fin l => (𝒜_const p).isRes (ord_const p (e_fc ν p)) = true).card :=
              congrArg Finset.card (Finset.filter_congr fun p _ => by rw [hfc_res ν p])
            dsimp only [pkt_full, pkt_z, r_of_c]; rw [h1, h2]
          · have h1 : (fun j : Fin l => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (ν (levelOf l j)))) =
                symOf_c (e_fc ν) := funext fun j => hfc_sym ν (levelOf l j)
            have h2 : (Finset.univ.filter fun p : Fin l => (𝒜_full p).isRes (ord_full p (ν p)) = true).card =
                (Finset.univ.filter fun p : Fin l => (𝒜_const p).isRes (ord_const p (e_fc ν p)) = true).card :=
              congrArg Finset.card (Finset.filter_congr fun p _ => by rw [hfc_res ν p])
            dsimp only [pkt_full, pkt_z, r_of_c]; rw [h1, h2]
          · unfold tensorMat
            simp only [Matrix.of_apply]
            refine Finset.prod_congr rfl fun p _ => ?_
            unfold polFacFull
            by_cases hp : p = p_sel
            · subst hp
              simp only [↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, z, Function.update_self]
              congr 1
            · simp only [hp, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, z, Function.update_of_ne hp]
              congr 1
          · dsimp only [d_rest, z]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p_sel), Function.update_self]
            have hsel_eq : e_fc ν p_sel = polSelOf n_const p_sel ν := Fin.ext rfl
            rw [hsel_eq]
            have her : (∑ p ∈ Finset.univ.erase p_sel, Function.update x_sel.h_p p_sel h' p (e_fc ν p)) =
                ∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (polRestOf n_const p_sel ν p) := by
              symm
              refine Finset.sum_bij (fun p _ => p.1)
                (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
                (fun p _ => ?_)
              rw [Function.update_of_ne p.2]; rfl
            rw [her]; ring
        · unfold predictedCost predictedWidth
          refine (Fintype.expect_equiv e_fc _ _ fun ν => ?_).symm
          dsimp only
          have hd_eq : d_rest (polRestOf n_const p_sel ν) + h' (polSelOf n_const p_sel ν) =
              (l : ℝ) ^ 6 + ∑ p : Fin l, z.h_p p (e_fc ν p) := by
            dsimp only [d_rest, z]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p_sel), Function.update_self]
            have hsel_eq : e_fc ν p_sel = polSelOf n_const p_sel ν := Fin.ext rfl
            rw [hsel_eq]
            have her : (∑ p ∈ Finset.univ.erase p_sel, Function.update x_sel.h_p p_sel h' p (e_fc ν p)) =
                ∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (polRestOf n_const p_sel ν p) := by
              symm
              refine Finset.sum_bij (fun p _ => p.1)
                (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
                (fun p _ => ?_)
              rw [Function.update_of_ne p.2]; rfl
            rw [her]; ring
          rw [hd_eq]; congr 1; congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          -- Transport `gammaJ` and `factorPivotCount` across `hn_full_eq p : n_full p = n_const p`!
          have hgam_piv : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (𝒜₁ 𝒜₂ : TensorAlphabet k)
              (ord₁ : Fin m₁ ≃ 𝒜₁.Letter) (ord₂ : Fin m₂ ≃ 𝒜₂.Letter)
              (M₁ : Matrix (Fin m₁) (Fin m₁) (𝓞 K)) (M₂ : Matrix (Fin m₂) (Fin m₂) (𝓞 K))
              (c₁ : Fin m₁) (c₂ : Fin m₂),
              (∀ i, 𝒜₁.sym (ord₁ i) = 𝒜₂.sym (ord₂ (finCongr hm i))) →
              (∀ i, 𝒜₁.isRes (ord₁ i) = 𝒜₂.isRes (ord₂ (finCongr hm i))) →
              M₁ = Matrix.reindex (finCongr hm).symm (finCongr hm).symm M₂ →
              c₂ = finCongr hm c₁ →
              gammaJ M₁ (factorScale (actSlots slots) 𝒜₁ ord₁ (decide (p.val < g₀ + 1)) D₀) c₁ -
                factorPivotCount (actSlots slots) 𝒜₁ ord₁ (decide (p.val < g₀ + 1)) M₁ c₁ =
              gammaJ M₂ (factorScale (actSlots slots) 𝒜₂ ord₂ (decide (p.val < g₀ + 1)) D₀) c₂ -
                factorPivotCount (actSlots slots) 𝒜₂ ord₂ (decide (p.val < g₀ + 1)) M₂ c₂ := by
            intro m₁ m₂ hm
            subst hm
            intro 𝒜₁ 𝒜₂ ord₁ ord₂ M₁ M₂ c₁ c₂ hsy hre hMeq hceq
            simp only [finCongr_refl, Equiv.refl_apply] at hsy hre hceq
            have hMeq' : M₁ = M₂ := by
              rw [hMeq]; ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
            subst hMeq' hceq
            have hpat (i : Fin m₁) :
                letterPatternLen (actSlots slots) 𝒜₁ (ord₁ i) = letterPatternLen (actSlots slots) 𝒜₂ (ord₂ i) := by
              unfold letterPatternLen
              have hv : (𝒜₁.sym (ord₁ i)).val = (𝒜₂.sym (ord₂ i)).val := congrArg Fin.val (hsy i)
              by_cases h : 0 < (𝒜₁.sym (ord₁ i)).val
              · rw [dite_eq_left h, dite_eq_left (hv ▸ h)]; congr 1; exact Fin.ext (by simp [hv])
              · rw [dite_eq_right h, dite_eq_right (hv ▸ h)]
            congr 1
            · congr 1; funext i; unfold factorScale; rw [hre i]
              have hv : (𝒜₁.sym (ord₁ i)).val = (𝒜₂.sym (ord₂ i)).val := congrArg Fin.val (hsy i)
              by_cases h1 : 𝒜₂.isRes (ord₂ i) = true
              · simp [h1]
              · simp only [h1, hv, hpat i]
            · unfold factorPivotCount factorPivotSpace markedSubspace
              refine Finset.sum_congr rfl fun u _ => congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
              congr 3; split_ifs with hbuilt
              · refine congrArg (Submodule.map ((M₁.map ⇑(algebraMap (𝓞 K) K))⁻¹ᵀ.mulVecLin))
                  (congrArg (Submodule.span K) (congrArg (Set.image _) (Set.ext fun i => ?_)))
                unfold letterMarkedAt
                have hv : (𝒜₁.sym (ord₁ i)).val = (𝒜₂.sym (ord₂ i)).val := congrArg Fin.val (hsy i)
                constructor
                · rintro ⟨h, ha⟩
                  exact ⟨hv ▸ h, by convert ha using 2; exact Fin.ext (congrArg (· - 1) hv.symm)⟩
                · rintro ⟨h, ha⟩
                  exact ⟨hv.symm ▸ h, by convert ha using 2; exact Fin.ext (congrArg (· - 1) hv)⟩
              · rfl
          refine hgam_piv (n_full p) (n_const p) (hn_full_eq p) (𝒜_full p) (𝒜_const p) (ord_full p) (ord_const p)
            (polFacFull n_const p_sel x_sel.M_fac M' p) (z.M_fac p) (ν p) (e_fc ν p)
            (fun i => by
              by_cases hp : p = p_sel
              · subst hp; exact (updateAlph_sym_self 𝒜_const n_const ord_const p_sel
                  (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) i).trans rfl
              · exact (updateAlph_sym_ne 𝒜_const n_const ord_const p_sel
                  (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp i).trans rfl)
            (fun i => by
              by_cases hp : p = p_sel
              · subst hp; exact (updateAlph_isRes_self 𝒜_const n_const ord_const p_sel
                  (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) i).trans rfl
              · exact (updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel
                  (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp i).trans rfl)
            (by
              unfold polFacFull; by_cases hp : p = p_sel
              · subst hp; simp only [↓reduceDIte, z, Function.update_self]
              · simp only [hp, ↓reduceDIte, z, Function.update_of_ne hp])
            rfl
      have hL := hmatch M_sel h_sel
      have hR := hmatch 1 0
      dsimp only [D₀, thmCD0] at hL hR ⊢
      rw [← hbase_eq] at hR
      simp only [Pi.zero_apply, add_zero] at hR
      calc _ = discAvg (g₀ + 1) y := hL.symm
        _ ≤ discAvg (g₀ + 1) (base g₀ x_sel (candIdx c)) + 2 * (l : ℝ) ^ (-(1 / 4 : ℝ)) := by
            linarith only [hwin]
        _ = _ := congrArg (· + 2 * (l : ℝ) ^ (-(1 / 4 : ℝ))) hR)
    -- (b) `hshift_U_bd` via `prop_C5_selected_shift` + `thmC_discrepancy_at`!
    (by
      dsimp only
      intro l_idx
      let u_step : ℝ := h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))
      let h_off_U (ν : ∀ p : Fin l, Fin (n_U p)) : ℝ :=
        ∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (polRestOf n_const p_sel ν p)
      have hcs := prop_C5_selected_shift (actSlots slots) 𝒜_U n_U ord_U hg₀
        (piMarkerState pkt_U) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) (family_of_runs run_U).choose
        P ((l : ℝ) ^ 300) (polFacU (p_b := p_b) (k_x := k_x) n_const p_sel x_sel.M_fac)
        hpolU_det (pr.a.width (l ^ 100)) D₀ (P_L l_idx) ((l : ℝ) ^ 200) h_off_U
        (D_base := (l : ℝ) ^ 6) (A_G := (l : ℝ) ^ (2 / 3 : ℝ))
        (s₁ := (l : ℝ) ^ 6 + h_star / 2) (s₂ := (l : ℝ) ^ 6 + h_star / 2 + u_step)
        (by positivity)
        (fun s hs => by
          let h_p_U (p : Fin l) (i : Fin (n_U p)) : ℝ :=
            if hp : p = p_sel then 0 else x_sel.h_p p (finCongr (by dsimp only [n_U, updateSize]; rw [Function.update_of_ne hp]) i)
          have hsum_eq (ν : ∀ p : Fin l, Fin (n_U p)) : s + h_off_U ν = s + ∑ p : Fin l, h_p_U p (ν p) := by
            congr 1; dsimp only [h_off_U]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p_sel)]
            have h0 : h_p_U p_sel (ν p_sel) = 0 := dite_eq_left rfl
            rw [h0, zero_add]
            refine Finset.sum_bij (fun p _ => p.1)
              (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
              (fun p _ => ?_)
            dsimp only [h_p_U]; rw [dite_eq_right p.2]
            rfl
          simp_rw [hsum_eq]
          exact thmC_discrepancy_at pr hdisj hh_star 𝒜_U n_U ord_U
            (fun p => by
              dsimp only [n_U, updateSize]; by_cases hp : p = p_sel
              · subst hp; rw [Function.update_self]; dsimp only [p_b]; omega
              · rw [Function.update_of_ne hp])
            hg₀ _ _ hpolU_det hpolU_bd hs.1 hs.2 h_p_U
            (fun p i₁ i₂ hle => by
              dsimp only [h_p_U]; by_cases hp : p = p_sel
              · simp [hp]
              · simp only [hp, ↓reduceDIte]; exact (hx_valid.2.2.1 p).2.1 hle)
            (fun p i => by
              dsimp only [h_p_U]; by_cases hp : p = p_sel
              · simp [hp, hh_star.le]
              · simp only [hp, ↓reduceDIte]; exact ⟨(hx_valid.2.2.1 p).2.2 _, (hx_valid.2.2.1 p).1 _⟩)
            (Nat.lt_add_right a_max l_idx.isLt) P)
        (by linarith only [hh_star, show (0 : ℝ) ≤ (l : ℝ) ^ 6 by positivity])
        (by dsimp only [u_step]; linarith only [show (0 : ℝ) ≤ u_step by dsimp only [u_step]; positivity])
        (by
          have hJ1 : (1 : ℝ) ≤ ((l ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l ^ 2 - 1 by omega)
          have hu_le : u_step ≤ h_star / 2 := by
            dsimp only [u_step]
            exact div_le_div_of_nonneg_left hh_star.le (by positivity) (by linarith only [hJ1])
          linarith only [hu_le, pr.hD_base_shift, show (0 : ℝ) ≤ (l : ℝ) ^ 6 by positivity])
      have hnp_sel : n_U p_sel = p_b + (k_x + 1) := by dsimp only [n_U, updateSize]; rw [Function.update_self]
      have hnp_sel_r : (n_U p_sel : ℝ) = ((p_b + (k_x + 1) : ℕ) : ℝ) := congrArg Nat.cast hnp_sel
      have hsum_er :
          (∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_U p) => (𝒜_U p).isRes (ord_U p c) = true).card : ℝ) / (n_U p : ℝ))) =
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_const p) => (𝒜_const p).isRes (ord_const p c) = true).card : ℝ) / (n_const p : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p ≠ p_sel := (Finset.mem_erase.mp hp).1
        have hnp : n_U p = n_const p := by dsimp only [n_U, updateSize]; rw [Function.update_of_ne hne]
        have hnp_r : (n_U p : ℝ) = (n_const p : ℝ) := congrArg Nat.cast hnp
        rw [hnp_r]; congr 1
        exact_mod_cast Finset.card_bij (fun c _ => finCongr hnp c)
          (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := (Finset.mem_filter.mp hc).2
            have heq := updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel
              (uSelAlphabet 𝒜_D (Equiv.refl _) e_xd hkeep_blank) (Equiv.refl _) hne c
            exact heq.symm.trans h⟩)
          (fun _ _ _ _ h => (finCongr hnp).injective h)
          (fun c hc => ⟨(finCongr hnp).symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have heq := updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel
              (uSelAlphabet 𝒜_D (Equiv.refl _) e_xd hkeep_blank) (Equiv.refl _) hne ((finCongr hnp).symm c)
            refine heq.trans ?_
            have hc2 := (Finset.mem_filter.mp hc).2
            simpa only [Equiv.apply_symm_apply] using hc2⟩, (finCongr hnp).apply_symm_apply c⟩)
      dsimp only [D₀, thmCD0] at hcs ⊢
      rw [hnp_sel_r, hsum_er] at hcs
      have hsub : ((l : ℝ) ^ 6 + h_star / 2 + u_step) - ((l : ℝ) ^ 6 + h_star / 2) = u_step := by ring
      rw [hsub] at hcs
      have hd1 : (fun ν => (l : ℝ) ^ 6 + h_star / 2 + u_step + h_off_U ν) =
          (fun ν => d_rest (polRestOf n_const p_sel ν) + h_star / 2 + u_step) :=
        funext fun ν => by dsimp only [d_rest, h_off_U]; ring
      have hd0 : (fun ν => (l : ℝ) ^ 6 + h_star / 2 + h_off_U ν) =
          (fun ν => d_rest (polRestOf n_const p_sel ν) + h_star / 2) :=
        funext fun ν => by dsimp only [d_rest, h_off_U]; ring
      rw [hd1, hd0] at hcs
      exact hcs)
    -- (c) `hshift_mid_bd` via `prop_C5_selected_shift` + `thmC_discrepancy_at`!
    (by
      dsimp only
      intro c l_idx
      have hpol1_det : ∀ p : Fin l, IsUnit (polFacFull n_const p_sel x_sel.M_fac (1 : Matrix (Fin N_full) (Fin N_full) (𝓞 K)) p).det := by
        intro p; unfold polFacFull; by_cases hp : p = p_sel
        · subst hp; simp
        · simp only [hp, ↓reduceDIte]; simpa only [Matrix.det_reindex_self] using hx_valid.1 p
      have hpol1_bd : ∀ p i a (ρ : K →+* ℂ),
          ‖ρ ((polFacFull n_const p_sel x_sel.M_fac (1 : Matrix (Fin N_full) (Fin N_full) (𝓞 K)) p i a : 𝓞 K) : K)‖ ≤ thmCBH pr := by
        intro p i a ρ; unfold polFacFull; by_cases hp : p = p_sel
        · subst hp; simp only [↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
          split_ifs
          · simp only [map_one, norm_one]; exact hBH1
          · simp only [map_zero, norm_zero]; exact zero_le_one.trans hBH1
        · simp only [hp, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply]; exact hx_valid.2.1 p _ _ ρ
      let h_off_F (ν : ∀ p : Fin l, Fin (n_full p)) : ℝ :=
        ∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (polRestOf n_const p_sel ν p)
      have hcs := prop_C5_selected_shift (actSlots slots) 𝒜_full n_full ord_full hg₀
        (piMarkerState (pkt_full c)) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) (family_of_runs (run_full c)).choose
        P ((l : ℝ) ^ 300) (polFacFull n_const p_sel x_sel.M_fac (1 : Matrix (Fin N_full) (Fin N_full) (𝓞 K)))
        hpol1_det (pr.a.width (l ^ 100)) D₀ (P_L l_idx) ((l : ℝ) ^ 200) h_off_F
        (D_base := (l : ℝ) ^ 6) (A_G := (l : ℝ) ^ (2 / 3 : ℝ))
        (s₁ := (l : ℝ) ^ 6) (s₂ := (l : ℝ) ^ 6 + h_star / 2)
        (by positivity)
        (fun s hs => by
          let h_p_F (p : Fin l) (i : Fin (n_full p)) : ℝ :=
            if hp : p = p_sel then 0 else x_sel.h_p p (finCongr (hn_full_eq p) i)
          have hsum_eq (ν : ∀ p : Fin l, Fin (n_full p)) : s + h_off_F ν = s + ∑ p : Fin l, h_p_F p (ν p) := by
            congr 1; dsimp only [h_off_F]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p_sel)]
            have h0 : h_p_F p_sel (ν p_sel) = 0 := dite_eq_left rfl
            rw [h0, zero_add]
            refine Finset.sum_bij (fun p _ => p.1)
              (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
              (fun p _ => ?_)
            dsimp only [h_p_F]; rw [dite_eq_right p.2]
            rfl
          simp_rw [hsum_eq]
          exact thmC_discrepancy_at pr hdisj hh_star 𝒜_full n_full ord_full
            (fun p => by rw [hn_full_eq p]) hg₀ _ _ hpol1_det hpol1_bd hs.1 hs.2 h_p_F
            (fun p i₁ i₂ hle => by
              dsimp only [h_p_F]; by_cases hp : p = p_sel
              · simp [hp]
              · simp only [hp, ↓reduceDIte]; exact (hx_valid.2.2.1 p).2.1 hle)
            (fun p i => by
              dsimp only [h_p_F]; by_cases hp : p = p_sel
              · simp [hp, hh_star.le]
              · simp only [hp, ↓reduceDIte]; exact ⟨(hx_valid.2.2.1 p).2.2 _, (hx_valid.2.2.1 p).1 _⟩)
            (Nat.lt_add_right a_max l_idx.isLt) P)
        (by linarith only [show (0 : ℝ) ≤ (l : ℝ) ^ 6 by positivity])
        (by linarith only [hh_star])
        (by linarith only [pr.hD_base_shift, show (0 : ℝ) ≤ (l : ℝ) ^ 6 by positivity])
      have hnp_sel : n_full p_sel = N + (k_x + 1) := by dsimp only [n_full, updateSize]; rw [Function.update_self]
      have hnp_sel_r : (n_full p_sel : ℝ) = ((N + (k_x + 1) : ℕ) : ℝ) := congrArg Nat.cast hnp_sel
      have hmZ_eq :
          (Finset.univ.filter fun j : Fin (n_full p_sel) => (𝒜_full p_sel).isRes (ord_full p_sel j) = true).card =
          (Finset.univ.filter fun j : Fin N => 𝒜_D.isRes ((Equiv.refl _) j) = true).card := by
        have hmem (a : Fin (N + (k_x + 1))) :
            (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).isRes a =
              match finSumFinEquiv.symm a with
              | .inl i => 𝒜_D.isRes ((Equiv.refl _) i)
              | .inr _ => false := rfl
        symm
        refine Finset.card_bij (fun j _ => (finCongr hnp_sel).symm (finSumFinEquiv (.inl j)))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [𝒜_full, ord_full]
            rw [updateAlph_isRes_self 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)]
            change (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).isRes
              ((finCongr hnp_sel) ((finCongr hnp_sel).symm (finSumFinEquiv (.inl j)))) = true
            rw [hmem, (finCongr hnp_sel).apply_symm_apply, finSumFinEquiv.symm_apply_apply]
            exact (Finset.mem_filter.mp hj).2⟩)
          (fun j₁ _ j₂ _ h => Sum.inl.inj (finSumFinEquiv.injective ((finCongr hnp_sel).symm.injective h)))
          (fun j hj => ?_)
        have hr := (Finset.mem_filter.mp hj).2
        dsimp only [𝒜_full, ord_full] at hr
        rw [updateAlph_isRes_self 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)] at hr
        change (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).isRes ((finCongr hnp_sel) j) = true at hr
        rw [hmem] at hr
        cases hs : finSumFinEquiv.symm (finCongr hnp_sel j) with
        | inl a =>
          rw [hs] at hr
          refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, ?_⟩
          have h2 := finSumFinEquiv.symm_apply_eq.mp hs
          rw [← h2, (finCongr hnp_sel).symm_apply_apply]
        | inr _ =>
          rw [hs] at hr; simp at hr
      have hsum_er :
          (∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun j : Fin (n_full p) => (𝒜_full p).isRes (ord_full p j) = true).card : ℝ) / (n_full p : ℝ))) =
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun j : Fin (n_const p) => (𝒜_const p).isRes (ord_const p j) = true).card : ℝ) / (n_const p : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p ≠ p_sel := (Finset.mem_erase.mp hp).1
        have hnp_r : (n_full p : ℝ) = (n_const p : ℝ) := congrArg Nat.cast (hn_full_eq p)
        rw [hnp_r]; congr 1
        exact_mod_cast Finset.card_bij (fun c _ => finCongr (hn_full_eq p) c)
          (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := (Finset.mem_filter.mp hc).2
            have heq := updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel
              (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hne c
            exact heq.symm.trans h⟩)
          (fun _ _ _ _ h => (finCongr (hn_full_eq p)).injective h)
          (fun c hc => ⟨(finCongr (hn_full_eq p)).symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have heq := updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel
              (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hne ((finCongr (hn_full_eq p)).symm c)
            refine heq.trans ?_
            have hc2 := (Finset.mem_filter.mp hc).2
            simpa only [Equiv.apply_symm_apply] using hc2⟩, (finCongr (hn_full_eq p)).apply_symm_apply c⟩)
      dsimp only [D₀, thmCD0] at hcs ⊢
      rw [hnp_sel_r, hmZ_eq, hsum_er] at hcs
      have hsub : ((l : ℝ) ^ 6 + h_star / 2) - (l : ℝ) ^ 6 = h_star / 2 := by ring
      rw [hsub] at hcs
      have hd1 : (fun ν => (l : ℝ) ^ 6 + h_star / 2 + h_off_F ν) =
          (fun ν => d_rest (polRestOf n_const p_sel ν) + h_star / 2) :=
        funext fun ν => by dsimp only [d_rest, h_off_F]; ring
      have hd0 : (fun ν => (l : ℝ) ^ 6 + h_off_F ν) =
          (fun ν => d_rest (polRestOf n_const p_sel ν)) :=
        funext fun ν => rfl
      rw [hd1, hd0] at hcs
      exact hcs)
    -- (d) `hshift_Y0_bd` via `prop_C5_selected_shift` on `y0SelAlphabet k k_x` + `matCost_reindex_equiv`!
    (by
      dsimp only
      intro c l_idx
      let n_Y0 := updateSize n_const p_sel (k_x + 1)
      let 𝒜_Y0 := updateAlph 𝒜_const p_sel (y0SelAlphabet k k_x)
      let ord_Y0 := updateOrd 𝒜_const n_const ord_const p_sel (y0SelAlphabet k k_x) (Equiv.refl _)
      let Word_Y0 := ∀ p : Fin l, Fin (n_Y0 p)
      let e_Y0 : Word_Y0 ≃ Fin (k_x + 1) × Rest :=
        { toFun := fun ν => (polSelOf n_const p_sel ν, polRestOf n_const p_sel ν)
          invFun := fun w => insWord n_const p_sel w.1 w.2
          left_inv := fun ν => funext fun p => by
            dsimp only [insWord, polSelOf, polRestOf]
            by_cases hp : p = p_sel
            · subst hp; simp
            · simp [hp]
          right_inv := fun ⟨a, α⟩ => Prod.ext (by simp [insWord, polSelOf])
            (funext fun ⟨p, hp⟩ => by simp [insWord, polRestOf, hp]) }
      let M_Y0_fac : ∀ p : Fin l, Matrix (Fin (n_Y0 p)) (Fin (n_Y0 p)) (𝓞 K) :=
        polFacFull n_const p_sel x_sel.M_fac (1 : Matrix (Fin (k_x + 1)) (Fin (k_x + 1)) (𝓞 K))
      have hM_Y0_det : ∀ p : Fin l, IsUnit (M_Y0_fac p).det := by
        intro p; unfold M_Y0_fac polFacFull; by_cases hp : p = p_sel
        · subst hp; simp
        · simp only [hp, ↓reduceDIte]; simpa only [Matrix.det_reindex_self] using hx_valid.1 p
      have hM_Y0_bd : ∀ p i a (ρ : K →+* ℂ), ‖ρ ((M_Y0_fac p i a : 𝓞 K) : K)‖ ≤ thmCBH pr := by
        intro p i a ρ; unfold M_Y0_fac polFacFull; by_cases hp : p = p_sel
        · subst hp; simp only [↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
          split_ifs
          · simp only [map_one, norm_one]; exact hBH1
          · simp only [map_zero, norm_zero]; exact zero_le_one.trans hBH1
        · simp only [hp, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply]; exact hx_valid.2.1 p _ _ ρ
      let pkt_Y0 (ν : Word_Y0) :=
        finishAt (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
          (fun p => Real.log p.share) (Function.update x_sel.cand (levelOf l p_sel) (candIdx c))
          (fun j => (𝒜_Y0 (levelOf l j)).sym (ord_Y0 (levelOf l j) (ν (levelOf l j)))) (g₀ + 1))
          (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * (Finset.univ.filter fun p : Fin l =>
            (𝒜_Y0 p).isRes (ord_Y0 p (ν p)) = true).card))
      let run_Y0 (ν : Word_Y0) := thmC_canonRun pr (pkt_Y0 ν)
        (exists_canonRun pr _
          ((Finset.card_filter_le (Finset.univ : Finset (Fin l)) _).trans (Finset.card_univ.trans (Fintype.card_fin l)).le)
          (g₀ + 1) hg₀
          (Function.update x_sel.cand (levelOf l p_sel) (candIdx c))
          (fun j => (𝒜_Y0 (levelOf l j)).sym (ord_Y0 (levelOf l j) (ν (levelOf l j)))))
      let h_off_Y0 (ν : Word_Y0) : ℝ :=
        ∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (polRestOf n_const p_sel ν p)
      have hcs := prop_C5_selected_shift (actSlots slots) 𝒜_Y0 n_Y0 ord_Y0 hg₀
        (piMarkerState pkt_Y0) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) (family_of_runs run_Y0).choose
        P ((l : ℝ) ^ 300) M_Y0_fac hM_Y0_det (pr.a.width (l ^ 100)) D₀ (P_L l_idx) ((l : ℝ) ^ 200) h_off_Y0
        (D_base := (l : ℝ) ^ 6) (A_G := (l : ℝ) ^ (2 / 3 : ℝ))
        (s₁ := (l : ℝ) ^ 6) (s₂ := (l : ℝ) ^ 6 + h_star)
        (by positivity)
        (fun s hs => by
          let h_p_Y0 (p : Fin l) (i : Fin (n_Y0 p)) : ℝ :=
            if hp : p = p_sel then 0
            else x_sel.h_p p (finCongr (by dsimp only [n_Y0, updateSize]; rw [Function.update_of_ne hp]) i)
          have hsum_eq (ν : Word_Y0) : s + h_off_Y0 ν = s + ∑ p : Fin l, h_p_Y0 p (ν p) := by
            congr 1; dsimp only [h_off_Y0]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p_sel)]
            have h0 : h_p_Y0 p_sel (ν p_sel) = 0 := dite_eq_left rfl
            rw [h0, zero_add]
            refine Finset.sum_bij (fun p _ => p.1)
              (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
              (fun p _ => ?_)
            dsimp only [h_p_Y0]; rw [dite_eq_right p.2]
            rfl
          simp_rw [hsum_eq]
          exact thmC_discrepancy_at pr hdisj hh_star 𝒜_Y0 n_Y0 ord_Y0
            (fun p => by
              dsimp only [n_Y0, updateSize]; by_cases hp : p = p_sel
              · subst hp; rw [Function.update_self]; omega
              · rw [Function.update_of_ne hp])
            hg₀ _ M_Y0_fac hM_Y0_det hM_Y0_bd hs.1 hs.2 h_p_Y0
            (fun p i₁ i₂ hle => by
              dsimp only [h_p_Y0]; by_cases hp : p = p_sel
              · simp [hp]
              · simp only [hp, ↓reduceDIte]; exact (hx_valid.2.2.1 p).2.1 hle)
            (fun p i => by
              dsimp only [h_p_Y0]; by_cases hp : p = p_sel
              · simp [hp, hh_star.le]
              · simp only [hp, ↓reduceDIte]; exact ⟨(hx_valid.2.2.1 p).2.2 _, (hx_valid.2.2.1 p).1 _⟩)
            (Nat.lt_add_right a_max l_idx.isLt) P)
        (by linarith only [show (0 : ℝ) ≤ (l : ℝ) ^ 6 by positivity])
        (by linarith only [hh_star])
        (by linarith only [pr.hD_base_shift, show (0 : ℝ) ≤ (l : ℝ) ^ 6 by positivity])
      -- Relate `tensorCost` on `Word_Y0` to `matCost` on `arr_Y0 c` via `matCost_reindex_equiv e_Y0`!
      have hpkt_Y0 (ν : Word_Y0) :
          (fun j : Fin l => (𝒜_Y0 (levelOf l j)).sym (ord_Y0 (levelOf l j) (ν (levelOf l j)))) =
          (fun j : Fin l => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j)
            (insWord n_const p_sel (finSumFinEquiv (.inr (e_Y0 ν).1)) (e_Y0 ν).2 (levelOf l j)))) ∧
          (Finset.univ.filter fun p : Fin l => (𝒜_Y0 p).isRes (ord_Y0 p (ν p)) = true).card =
          (Finset.univ.filter fun p : Fin l => (𝒜_full p).isRes (ord_full p
            (insWord n_const p_sel (finSumFinEquiv (.inr (e_Y0 ν).1)) (e_Y0 ν).2 p)) = true).card := by
        constructor
        · funext j; generalize levelOf l j = p
          by_cases hp : p = p_sel
          · subst hp
            dsimp only [𝒜_Y0, ord_Y0, 𝒜_full, ord_full]
            rw [updateAlph_sym_self 𝒜_const n_const ord_const p_sel (y0SelAlphabet k k_x) (Equiv.refl _),
              updateAlph_sym_self 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)]
            have hupd : updateSize n_const p_sel N_full p_sel = N + (k_x + 1) := by
              dsimp only [updateSize]; rw [Function.update_self]
            have harg : (finCongr hupd)
                (insWord n_const p_sel (finSumFinEquiv (.inr (e_Y0 ν).1)) (e_Y0 ν).2 p_sel) =
                finSumFinEquiv (.inr (e_Y0 ν).1) := by
              dsimp only [insWord]; rw [dite_eq_left rfl]; exact (finCongr hupd).apply_symm_apply _
            change (0 : Fin (k + 1)) =
              (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).sym
                ((finCongr hupd) (insWord n_const p_sel (finSumFinEquiv (.inr (e_Y0 ν).1)) (e_Y0 ν).2 p_sel))
            rw [harg]; dsimp only [fullSelAlphabet]; rw [finSumFinEquiv.symm_apply_apply]
          · dsimp only [𝒜_Y0, ord_Y0, 𝒜_full, ord_full]
            rw [updateAlph_sym_ne 𝒜_const n_const ord_const p_sel (y0SelAlphabet k k_x) (Equiv.refl _) hp,
              updateAlph_sym_ne 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp]
            congr 2; apply Fin.ext; simp [e_Y0, insWord, polRestOf, hp, finCongr, Fin.val_cast]
        · refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
          by_cases hp : p = p_sel
          · subst hp
            dsimp only [𝒜_Y0, ord_Y0, 𝒜_full, ord_full]
            rw [updateAlph_isRes_self 𝒜_const n_const ord_const p_sel (y0SelAlphabet k k_x) (Equiv.refl _),
              updateAlph_isRes_self 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)]
            have hupd : updateSize n_const p_sel N_full p_sel = N + (k_x + 1) := by
              dsimp only [updateSize]; rw [Function.update_self]
            have harg : (finCongr hupd)
                (insWord n_const p_sel (finSumFinEquiv (.inr (e_Y0 ν).1)) (e_Y0 ν).2 p_sel) =
                finSumFinEquiv (.inr (e_Y0 ν).1) := by
              dsimp only [insWord]; rw [dite_eq_left rfl]; exact (finCongr hupd).apply_symm_apply _
            change (false = true) ↔
              ((fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).isRes
                ((finCongr hupd) (insWord n_const p_sel (finSumFinEquiv (.inr (e_Y0 ν).1)) (e_Y0 ν).2 p_sel)) = true)
            rw [harg]; dsimp only [fullSelAlphabet]; rw [finSumFinEquiv.symm_apply_apply]
          · dsimp only [𝒜_Y0, ord_Y0, 𝒜_full, ord_full]
            rw [updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel (y0SelAlphabet k k_x) (Equiv.refl _) hp,
              updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp]
            have hidx : (finCongr (by dsimp only [updateSize]; rw [Function.update_of_ne hp]) :
                  Fin (updateSize n_const p_sel (k_x + 1) p) ≃ Fin (n_const p)) (ν p) =
                (finCongr (by dsimp only [updateSize]; rw [Function.update_of_ne hp]) :
                  Fin (updateSize n_const p_sel N_full p) ≃ Fin (n_const p))
                  (insWord n_const p_sel (finSumFinEquiv (.inr (e_Y0 ν).1)) (e_Y0 ν).2 p) := by
              apply Fin.ext; simp [e_Y0, insWord, polRestOf, hp, finCongr, Fin.val_cast]
            rw [hidx]
      let rb_Y0 : TwoBand.Calibration.Period.Original (piMarkerState pkt_Y0).R pr.a.δ pr.ta
          (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) := (family_of_runs run_Y0).choose
      let rb_Y0_rhs : TwoBand.Calibration.Period.Original
          (piMarkerState fun w : Fin (k_x + 1) × Rest =>
            pkt_full c (insWord n_const p_sel (finSumFinEquiv (.inr w.1)) w.2)).R
          pr.a.δ pr.ta (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) :=
        (family_of_runs fun w : Fin (k_x + 1) × Rest =>
          run_full c (insWord n_const p_sel (finSumFinEquiv (.inr w.1)) w.2)).choose
      have htc_Y0 (shift_c : ℝ) :
          tensorCost (piMarkerState pkt_Y0) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
              rb_Y0 P ((l : ℝ) ^ 300) M_Y0_fac (P_L l_idx) ((l : ℝ) ^ 200)
              (fun ν => ((l : ℝ) ^ 6 + shift_c) + h_off_Y0 ν) =
          matCost (piMarkerState fun w : Fin (k_x + 1) × Rest => pkt_full c (insWord n_const p_sel (finSumFinEquiv (.inr w.1)) w.2))
              (fun w p d => (w, p, d)) (fun _ => pr.a.S.M)
              rb_Y0_rhs
              P ((l : ℝ) ^ 300)
              (Matrix.of fun w₁ w₂ : Fin (k_x + 1) × Rest =>
                (if w₁.1 = w₂.1 then (1 : 𝓞 K) else 0) *
                  ∏ p : {p : Fin l // p ≠ p_sel}, x_sel.M_fac p.1 (w₁.2 p) (w₂.2 p))
              (P_L l_idx) ((l : ℝ) ^ 200) (fun w => d_rest w.2 + shift_c) := by
        rw [← matCost_eq_tensorCost]
        refine matCost_reindex_equiv e_Y0 _ _
          (fun ν => by dsimp only [pkt_Y0, pkt_full]; rw [(hpkt_Y0 ν).1, (hpkt_Y0 ν).2])
          (fun _ => pr.a.S.M) (fun _ => pr.a.S.M) (fun _ => rfl)
          run_Y0 _
          (fun ν => thmC_canonRun_heq pr _ _ (by dsimp only [pkt_Y0, pkt_full]; rw [(hpkt_Y0 ν).1, (hpkt_Y0 ν).2]))
          (tensorMat M_Y0_fac) _
          (fun ν₁ ν₂ => by
            unfold tensorMat
            simp only [Matrix.of_apply]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p_sel)]
            congr 1
            · unfold M_Y0_fac polFacFull
              simp only [↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e_Y0]
              congr 1
            · symm
              refine Finset.prod_bij (fun p _ => p.1)
                (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩)
                (fun p _ => ?_)
              unfold M_Y0_fac polFacFull
              simp only [p.2, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, e_Y0]
              rfl)
          P (P_L l_idx) ((l : ℝ) ^ 200) _ _ (fun ν => by dsimp only [e_Y0, d_rest, h_off_Y0, Equiv.coe_fn_mk]; ring)
      have hnp_sel : n_Y0 p_sel = k_x + 1 := by dsimp only [n_Y0, updateSize]; rw [Function.update_self]
      have hnp_sel_r : (n_Y0 p_sel : ℝ) = ((k_x + 1 : ℕ) : ℝ) := congrArg Nat.cast hnp_sel
      have hmZ_0 : (Finset.univ.filter fun j : Fin (n_Y0 p_sel) => (𝒜_Y0 p_sel).isRes (ord_Y0 p_sel j) = true).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        dsimp only [𝒜_Y0, ord_Y0]
        rw [updateAlph_isRes_self 𝒜_const n_const ord_const p_sel (y0SelAlphabet k k_x) (Equiv.refl _)]
        simp [y0SelAlphabet]
      have hsum_er :
          (∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun j : Fin (n_Y0 p) => (𝒜_Y0 p).isRes (ord_Y0 p j) = true).card : ℝ) / (n_Y0 p : ℝ))) =
          ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun j : Fin (n_const p) => (𝒜_const p).isRes (ord_const p j) = true).card : ℝ) / (n_const p : ℝ)) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p ≠ p_sel := (Finset.mem_erase.mp hp).1
        have hnp : n_Y0 p = n_const p := by dsimp only [n_Y0, updateSize]; rw [Function.update_of_ne hne]
        have hnp_r : (n_Y0 p : ℝ) = (n_const p : ℝ) := congrArg Nat.cast hnp
        rw [hnp_r]; congr 1
        exact_mod_cast Finset.card_bij (fun j _ => finCongr hnp j)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h := (Finset.mem_filter.mp hj).2
            have heq := updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel
              (y0SelAlphabet k k_x) (Equiv.refl _) hne j
            exact heq.symm.trans h⟩)
          (fun _ _ _ _ h => (finCongr hnp).injective h)
          (fun j hj => ⟨(finCongr hnp).symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have heq := updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel
              (y0SelAlphabet k k_x) (Equiv.refl _) hne ((finCongr hnp).symm j)
            refine heq.trans ?_
            have hj2 := (Finset.mem_filter.mp hj).2
            simpa only [Equiv.apply_symm_apply] using hj2⟩, (finCongr hnp).apply_symm_apply j⟩)
      dsimp only [D₀, thmCD0] at hcs ⊢
      rw [hnp_sel_r, hmZ_0, hsum_er, Nat.cast_zero, zero_mul, zero_mul, sub_zero,
        show ((l : ℝ) ^ 6 + h_star) - (l : ℝ) ^ 6 = h_star by ring] at hcs
      have h1 := htc_Y0 h_star
      have h0 := htc_Y0 0
      simp only [add_zero] at h0
      rw [h1, h0] at hcs
      exact hcs)
  obtain ⟨c_sel, hc_sel⟩ := hc6
  refine ⟨g₀, hg₀, x_sel, c_sel, hx_valid.1, hx_valid.2.1, hx_valid.2.2.1, hx_valid.2.2.2, ?_⟩
  dsimp only
  intro M_D hdet_D hbd_D h' hh'
  let arr_D := piMarkerState fun w : Fin N × Rest => pkt_full c_sel (insWord n_const p_sel (finSumFinEquiv (.inl w.1)) w.2)
  let rb_D : TwoBand.Calibration.Period.Original arr_D.R pr.a.δ pr.ta
      (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) :=
    (family_of_runs fun w : Fin N × Rest => run_full c_sel (insWord n_const p_sel (finSumFinEquiv (.inl w.1)) w.2)).choose
  let M_D_full (M : Matrix (Fin N) (Fin N) (𝓞 K)) : Matrix (Fin N × Rest) (Fin N × Rest) (𝓞 K) :=
    Matrix.of fun w₁ w₂ => M w₁.1 w₂.1 * ∏ p : {p : Fin l // p ≠ p_sel}, x_sel.M_fac p.1 (w₁.2 p) (w₂.2 p)
  let b_L (l_idx : Fin l) : ℝ :=
    (Module.finrank ℚ K : ℝ) * (pr.a.width (l ^ 100) - Real.log (P_L l_idx : ℝ)) -
      (Module.finrank ℚ K : ℝ) * D₀ *
        ∑ p ∈ Finset.univ.erase p_sel,
          (((Finset.univ.filter fun c : Fin (n_const p) => (𝒜_const p).isRes (ord_const p c) = true).card : ℝ) /
            (n_const p : ℝ))
  let I_D (l_idx : Fin l) : ℝ :=
    (N : ℝ) *
      (matCost arr_D (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) rb_D P ((l : ℝ) ^ 300)
          (M_D_full M_D) (P_L l_idx) ((l : ℝ) ^ 200) (fun w => d_rest w.2 + h' w.1) -
       matCost arr_D (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) rb_D P ((l : ℝ) ^ 300)
          (M_D_full 1) (P_L l_idx) ((l : ℝ) ^ 200) (fun w => d_rest w.2))
  let Pi_D (l_idx : Fin l) : ℝ :=
    ∑ j : Fin N, h' j *
      (b_L l_idx + gammaJ M_D (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) j -
        factorPivotCount (actSlots slots) 𝒜_D (Equiv.refl _) true M_D j)
  change |𝔼 l_idx : Fin l, (I_D l_idx - Pi_D l_idx)| ≤ _
  have hpol := hc_sel M_D hdet_D hbd_D h' hh'
  have hneg : (𝔼 l_idx : Fin l, (I_D l_idx - Pi_D l_idx)) =
      -(𝔼 l_idx : Fin l, (Pi_D l_idx - I_D l_idx)) := by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l_idx _ => by ring
  have hεup_nn : 0 ≤ ((N + (k_x + 1) : ℕ) : ℝ) * (2 * (l : ℝ) ^ (-(1 / 4 : ℝ))) := by positivity
  have hεpol_nn : 0 ≤
      2 * (((p_b + (k_x + 1) : ℕ) : ℝ) *
        (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * (h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))) +
          h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ)) * ((Module.finrank ℚ K : ℝ) * (pr.R_sh + Real.log 2 + 7)))) +
      (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * h_star) +
      h_star * (N : ℝ) * (10 * (Module.finrank ℚ K : ℝ) * Real.sqrt N *
        (Real.sqrt N * pr.S_min⁻¹ * ((N.factorial : ℝ) * pr.B_M ^ N) ^ Module.finrank ℚ K *
          ((N : ℝ) * pr.C_K * (Real.sqrt N * pr.B_M * pr.S_max) +
            Real.sqrt (k_x + 1) * ((Module.finrank ℚ K * N + 1 : ℕ) : ℝ)) / Real.exp ((l : ℝ) ^ 3))) +
      ((N + (k_x + 1) : ℕ) : ℝ) * (2 * (l : ℝ) ^ (-(1 / 4 : ℝ))) := by
    have h1 : 0 ≤ pr.S_min⁻¹ := inv_nonneg.mpr (thmC_Smin_pos pr).le
    have h2 : 0 ≤ pr.B_M := zero_le_one.trans (thmC_BM_ge1 pr)
    have h3 : 0 ≤ pr.S_max := zero_le_one.trans (thmC_Smax_ge1 pr)
    have h4 : 0 ≤ pr.C_K := zero_le_one.trans pr.hC_K1
    have h5 : 0 ≤ pr.R_sh + Real.log 2 + 7 := by
      have := pr.hR_sh_nn; have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num); linarith only [this, pr.hR_sh_nn]
    positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hpol1 :
      -(((N + (k_x + 1) : ℕ) : ℝ) * (2 * (l : ℝ) ^ (-(1 / 4 : ℝ)))) ≤
        𝔼 l_idx : Fin l, (Pi_D l_idx - I_D l_idx) := hpol.1
  have hpol2 :
      𝔼 l_idx : Fin l, (Pi_D l_idx - I_D l_idx) ≤
        ((N + 1 : ℕ) : ℝ) *
          (2 * (((p_b + (k_x + 1) : ℕ) : ℝ) *
            (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * (h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ))) +
              h_star / (2 * ((l ^ 2 - 1 : ℕ) : ℝ)) * ((Module.finrank ℚ K : ℝ) * (pr.R_sh + Real.log 2 + 7)))) +
          (((N + (k_x + 1) : ℕ) : ℝ) + ((k_x + 1 : ℕ) : ℝ)) * (8 * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) ^ 6 * h_star) +
          h_star * (N : ℝ) * (10 * (Module.finrank ℚ K : ℝ) * Real.sqrt N *
            (Real.sqrt N * pr.S_min⁻¹ * ((N.factorial : ℝ) * pr.B_M ^ N) ^ Module.finrank ℚ K *
              ((N : ℝ) * pr.C_K * (Real.sqrt N * pr.B_M * pr.S_max) +
                Real.sqrt (k_x + 1) * ((Module.finrank ℚ K * N + 1 : ℕ) : ℝ)) / Real.exp ((l : ℝ) ^ 3))) +
          ((N + (k_x + 1) : ℕ) : ℝ) * (2 * (l : ℝ) ^ (-(1 / 4 : ℝ)))) +
        (N : ℝ) * (((N + (k_x + 1) : ℕ) : ℝ) * (2 * (l : ℝ) ^ (-(1 / 4 : ℝ)))) := hpol.2
  rw [abs_le]
  constructor
  · linarith only [hpol2, hneg]
  · have hle : ((N + (k_x + 1) : ℕ) : ℝ) * (2 * (l : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        (N : ℝ) * (((N + (k_x + 1) : ℕ) : ℝ) * (2 * (l : ℝ) ^ (-(1 / 4 : ℝ)))) :=
      le_mul_of_one_le_left hεup_nn hN1
    linarith only [hpol1, hneg, hle, hεpol_nn, Nat.cast_nonneg (α := ℝ) (N + 1),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (N + 1)) hεpol_nn]

end SelectedBases

/-! ## Section 4 · Building `CalibratedSystem` & Main Theorems (`thm_C`, `thm_C_E0`, `thm_C_cyclotomic`) -/

section MainTheorems

variable {K : Type} [Field K] [NumberField K] [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K]
variable {tree : GateTree} {k r : ℕ} [NeZero (k + r)]
variable {ι_s : Type*} [Fintype ι_s] {slots : ι_s → MarkingSlot K tree k}
variable {L_row : Fin k → Fin r → 𝓞 K} {S_P : Finset Nat.Primes}
variable {h_star slack ε_tol : ℝ} {a_max l : ℕ}

omit [Profiles] [Bose] [Degree.SegreTheory] in
/-- Pointwise norm bound on leaf coordinates of any `subprogram` packet state (from
`finishAt_expansion_proj` + `log_signedProduct_subprogram_bounds`). -/
private lemma thmC_leaf_norm_le
    (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    (hsub_sum_le : ((tree.numLeaves : ℝ) * (l : ℝ) ^ 2 + ∑ i : Fin k, rowWeight slots i) /
      (Module.finrank ℚ K : ℝ) ≤ (l : ℝ) ^ 3)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    {c g₀ : ℕ} (hc : c ≤ l) (hg₀ : g₀ < l)
    (cand : Fin l → Fin (l ^ 2)) (sym : Fin l → Fin (k + 1))
    (p : LeafPath tree) (d : Fin pr.a.q)
    (w : (finishAt (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
      (fun q => Real.log q.share) cand sym (g₀ + 1)) (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * c))).X)
    (ρ : K →+* ℂ) :
    ‖ρ (((finishAt (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
      (fun q => Real.log q.share) cand sym (g₀ + 1))
      (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * c))).R (p, d)).z w : K)‖ ≤
      Real.exp ((l : ℝ) ^ 105) := by
  let rs := subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
    (fun q => Real.log q.share) cand sym (g₀ + 1)
  let n := l ^ 100 - l ^ 2 * c
  have hC1 : (1 : ℝ) ≤ max 1 (pr.a.C + pr.a.B) := le_max_left _ _
  have hsteps_le : (costSteps rs : ℝ) ≤ maxSteps (LeafPath tree × Fin pr.e) k pr.e (l : ℝ) := by
    refine (Nat.cast_le.mpr (costSteps_le rs)).trans ?_
    rw [Nat.cast_mul, subprogram_length pr.U _ _ cand sym hg₀]
    have hgG : ((g₀ + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hg₀
    exact mul_le_mul_of_nonneg_right hgG (Nat.cast_nonneg _)
  have hW1_nn : 0 ≤ Real.log 2 + pr.C_corr + Real.log (digitConstant K) +
      (((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8 + 1) := by
    have hw : 0 ≤ ((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8 + 1 :=
      (pr.U.Z.p (some 0)).toRawSplit.lp_pos.le.trans ((prime_limits pr.U pr.hε2).2 0)
    exact add_nonneg (add_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) pr.hC_corr_nn)
      (Real.log_nonneg (one_le_digitConstant K))) hw
  obtain ⟨b_rem, hb_eq, hb_bd⟩ := finishAt_expansion_proj rs (rawState pr.a pr.ta n) w (p, d)
  have hsp_eq := (log_signedProduct_subprogram_bounds pr.U Prod.fst (fun q => Real.log q.share)
    cand sym hg₀ rfl rfl (p, d)).2
  have hsp_pos : (0 : ℝ) < ((signedProduct rs (p, d)).natAbs : ℝ) :=
    Nat.cast_pos.mpr (signedProduct_pos rs (p, d))
  have hsp_le : ((signedProduct rs (p, d)).natAbs : ℝ) ≤
      Real.exp (subNominalLength pr.U sym (g₀ + 1) hg₀ p / (pr.e : ℝ) + productError tree k pr.e (l : ℝ)) := by
    rw [← Real.exp_log hsp_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hsp_eq])
  have hraw_le : ‖ρ (((rawState pr.a pr.ta n).R (p, d)).z (finishProj rs (rawState pr.a pr.ta n) w) : K)‖ ≤
      max 1 (pr.a.C + pr.a.B) * Real.exp (p.share * pr.a.width n) :=
    (pr.a.leaf_small n p _ d ρ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hrem_le : ‖ρ (b_rem : K)‖ ≤ Real.exp (p.share * pr.a.width n) := by
    refine (hb_bd ρ).trans ((finishBound_le rs (p, d) ρ pr.hε2 pr.hC_corr_nn).trans (Real.exp_le_exp.mpr ?_))
    exact (mul_le_mul_of_nonneg_right hsteps_le hW1_nn).trans (pr.hdom_leaf c hc p)
  have hsub_nn : 0 ≤ subNominalLength pr.U sym (g₀ + 1) hg₀ p := by
    unfold subNominalLength oneLevelFillerLength
    refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j_e _ => ?_))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun D _ => D.len_pos.le)
    rw [← tilingPlan_pieces_sum (pr.U.Z.P (p, j_e)) pr.U.Z.placed.degree]
    exact Finset.sum_nonneg fun fi hfi => (pr.U.Z.P (p, j_e)).piece_bounds pr.U.Z.placed.degree le_rfl fi hfi |>.1.le
  have hprod_nn : 0 ≤ productError tree k pr.e (l : ℝ) := by unfold productError; positivity
  have hrow_bd : ‖ρ (((finishAt rs (rawState pr.a pr.ta n)).R (p, d)).z w : K)‖ ≤
      2 * max 1 (pr.a.C + pr.a.B) *
        Real.exp (p.share * pr.a.width n + subNominalLength pr.U sym (g₀ + 1) hg₀ p / (pr.e : ℝ) +
          productError tree k pr.e (l : ℝ)) := by
    rw [hb_eq, RingOfIntegers.coe_eq_algebraMap, map_add, map_add]
    refine (norm_add_le _ _).trans ?_
    rw [map_mul, map_mul, norm_mul, ← RingOfIntegers.coe_eq_algebraMap, norm_integer]
    have hmain : ((signedProduct rs (p, d)).natAbs : ℝ) *
        ‖ρ (((rawState pr.a pr.ta n).R (p, d)).z (finishProj rs (rawState pr.a pr.ta n) w) : K)‖ ≤
        max 1 (pr.a.C + pr.a.B) *
          Real.exp (p.share * pr.a.width n + subNominalLength pr.U sym (g₀ + 1) hg₀ p / (pr.e : ℝ) +
            productError tree k pr.e (l : ℝ)) := by
      refine (mul_le_mul hsp_le hraw_le (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hrem2 : ‖ρ (b_rem : K)‖ ≤ max 1 (pr.a.C + pr.a.B) *
        Real.exp (p.share * pr.a.width n + subNominalLength pr.U sym (g₀ + 1) hg₀ p / (pr.e : ℝ) +
          productError tree k pr.e (l : ℝ)) :=
      (hrem_le.trans (Real.exp_le_exp.mpr (by linarith only [div_nonneg hsub_nn (Nat.cast_nonneg (α := ℝ) pr.e), hprod_nn]))).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le hC1)
    linarith only [hmain, hrem2]
  have hsub_le : subNominalLength pr.U sym (g₀ + 1) hg₀ p / (pr.e : ℝ) ≤ (l : ℝ) ^ 3 := by
    rw [subNominalLength_selected_decomp (actSlots slots) (actSlots_disj slots hdisj) pr.U sym hg₀ p]
    have hold : oldNominalLen pr.U sym g₀ hg₀ p ≤ (l : ℝ) ^ 2 := pr.hsub_old_le g₀ hg₀ sym p
    have hleaf_le :
        (if h : 0 < (sym (levelOf l ⟨g₀, hg₀⟩)).val then
          leafWeight (actSlots slots) ⟨(sym (levelOf l ⟨g₀, hg₀⟩)).val - 1,
            by have := (sym (levelOf l ⟨g₀, hg₀⟩)).isLt; omega⟩ p
        else 0) ≤ ∑ i : Fin k, rowWeight slots i := by
      split_ifs with h
      · rw [leafWeight_actSlots]
        refine le_trans (Finset.single_le_sum (f := fun q : LeafPath tree => leafWeight slots _ q)
          (fun q _ => Finset.sum_nonneg fun u _ => by split_ifs; exact (slots u).band.len_pos.le; exact le_rfl)
          (Finset.mem_univ p)) ?_
        exact Finset.single_le_sum (f := fun i : Fin k => rowWeight slots i)
          (fun i _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun u _ => by
            split_ifs; exact (slots u).band.len_pos.le; exact le_rfl) (Finset.mem_univ _)
      · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun u _ => by
          split_ifs; exact (slots u).band.len_pos.le; exact le_rfl
    have hnl1 : (1 : ℝ) ≤ (tree.numLeaves : ℝ) := by exact_mod_cast tree.numLeaves_pos
    have hG2_nn : (0 : ℝ) ≤ (l : ℝ) ^ 2 := by positivity
    have he_r : (pr.e : ℝ) = (Module.finrank ℚ K : ℝ) := congrArg Nat.cast pr.he_eq
    rw [he_r]
    refine (div_le_div_of_nonneg_right (add_le_add (hold.trans (le_mul_of_one_le_left hG2_nn hnl1)) hleaf_le)
      (Nat.cast_nonneg _)).trans hsub_sum_le
  have hsh_le1 : p.share ≤ 1 := by
    unfold LeafPath.share
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hw_le : p.share * pr.a.width n ≤ (l : ℝ) ^ 102 :=
    (mul_le_mul_of_nonneg_right hsh_le1 (raw_width_nonneg pr.a n)).trans (by rw [one_mul]; exact (pr.ha_wide c hc).2)
  have h2C_pos : 0 < 2 * max 1 (pr.a.C + pr.a.B) := by linarith only [hC1]
  refine hrow_bd.trans ?_
  rw [← Real.exp_log h2C_pos, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hnb := pr.hnorm_bd
  have hlogNf : 0 ≤ (l : ℝ) * Real.log (max 1 ((((k + r) + (k + r)) + ((if 0 < k then k else 1) + 1) : ℕ) : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hlogBH : 0 ≤ (l : ℝ) * Real.log (max 1 (thmCBH pr)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  dsimp only [thmCBH] at hlogBH hnb
  linarith only [hw_le, hsub_le, pr.hR_sh_nn, hlogNf, hlogBH, hnb]

set_option maxHeartbeats 4000000 in
/-- Constructs the complete `CalibratedSystem` at scale `l` from a `ThmCParams` bundle and
the selected-level polarization witness `thmC_selected_bases`! -/
theorem thmC_build_system
    (pr : ThmCParams K tree k r slots L_row S_P h_star slack ε_tol a_max l)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (hind : ∀ u : ι_s, IndepOnOrder L_row (slots u).order)
    (hh_star : 0 < h_star) (hε_tol : 0 < ε_tol)
    (hsub_sum_le : ((tree.numLeaves : ℝ) * (l : ℝ) ^ 2 + ∑ i : Fin k, rowWeight slots i) /
      (Module.finrank ℚ K : ℝ) ≤ (l : ℝ) ^ 3)
    (P : WindowPrice.System K) :
    ∃ sys : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max (l : ℝ),
      sys.err ≤ ε_tol := by
  let N := (k + r) + (k + r)
  let k_x := if 0 < k then k else 1
  let N_full := N + (k_x + 1)
  let 𝒜_D := thmCAlphabetD k r
  let 𝒜_const : Fin l → TensorAlphabet k := fun _ => fullSelAlphabet 𝒜_D (Equiv.refl _) k_x
  let n_const : Fin l → ℕ := fun _ => N_full
  let ord_const : ∀ p : Fin l, Fin (n_const p) ≃ (𝒜_const p).Letter := fun _ => Equiv.refl _
  let D₀ : ℝ := thmCD0 pr
  let P_mod (j : ℕ) : ℕ := pr.D_prod ^ (j + 1)
  have hl4 : 4 ≤ l := le_trans (le_max_left 4 a_max) pr.hl_ge
  have hl_pos : 0 < l := by omega
  have _ : NeZero l := ⟨hl_pos.ne'⟩
  have _ : NeZero pr.a.q := ⟨pr.a.hq.ne'⟩
  have hG_ge4 : (4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl4
  have hG_pos : (0 : ℝ) < (l : ℝ) := by linarith only [hG_ge4]
  have hD_prod_pos : 0 < pr.D_prod := by rw [pr.hD_prod_eq]; exact Finset.prod_pos fun p _ => p.property.pos
  have hBH1 : 1 ≤ thmCBH pr := thmCBH_ge1 pr
  have hkr_pos : 0 < k + r := NeZero.pos (k + r)
  have _ : Nonempty (Fin (k + r)) := ⟨⟨0, hkr_pos⟩⟩
  have _ : Nonempty (Fin N) := ⟨⟨0, by dsimp only [N]; omega⟩⟩
  have _ : ∀ p : Fin l, Nonempty (Fin (n_const p)) := fun _ => ⟨⟨0, by dsimp only [n_const, N_full, N]; omega⟩⟩
  -- Run `thmC_selected_bases`!
  have hsel_stmt := thmC_selected_bases pr hdisj hh_star P
  unfold thmCSelectedBasesStmt at hsel_stmt
  obtain ⟨g₀, hg₀, x_sel, c_sel, hx_det, hx_bd, hx_hp, hx_ge, hc_sel⟩ := hsel_stmt
  let p_sel : Fin l := ⟨g₀, hg₀⟩
  let l_sel : Fin l := levelOf l p_sel
  let cand_sel : Fin l → Fin (l ^ 2) := Function.update x_sel.cand l_sel (candIdx c_sel)
  let n_full := updateSize n_const p_sel N_full
  let 𝒜_full := updateAlph 𝒜_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x)
  let ord_full := updateOrd 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)
  let Word_full := ∀ p : Fin l, Fin (n_full p)
  let Rest := ∀ p : {p : Fin l // p ≠ p_sel}, Fin (n_const p.1)
  have _ : Nonempty Rest := ⟨fun p => ⟨0, by dsimp only [n_const, N_full, N]; omega⟩⟩
  let pkt_full (ν : Word_full) :=
    finishAt (subprogram pr.U (Prod.fst : LeafPath tree × Fin pr.a.q → LeafPath tree)
      (fun p => Real.log p.share) cand_sel
      (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (ν (levelOf l j)))) (g₀ + 1))
      (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * (Finset.univ.filter fun p : Fin l =>
        (𝒜_full p).isRes (ord_full p (ν p)) = true).card))
  let run_full (ν : Word_full) := thmC_canonRun pr (pkt_full ν)
    (exists_canonRun pr _ (Finset.card_filter_le _ _ |>.trans (by simp)) (g₀ + 1) hg₀ cand_sel
      (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (ν (levelOf l j)))))
  let embed_D (w : Fin N × Rest) : Word_full :=
    insWord n_const p_sel (finSumFinEquiv (.inl w.1)) w.2
  let pkt_D (w : Fin N × Rest) := pkt_full (embed_D w)
  let run_D (w : Fin N × Rest) := run_full (embed_D w)
  let M_rest : Matrix Rest Rest (𝓞 K) :=
    Matrix.of fun α β => ∏ p : {p : Fin l // p ≠ p_sel}, x_sel.M_fac p.1 (α p) (β p)
  have hdet_rest : IsUnit (@Matrix.det Rest (Classical.decEq Rest) _ (𝓞 K) _ M_rest) := by
    rw [matrix_det_decEq_eq (Classical.decEq Rest) inferInstance M_rest]
    exact isUnit_det_prod_matrix (n := fun p : {p : Fin l // p ≠ p_sel} => n_const p.1)
      (fun p : {p : Fin l // p ≠ p_sel} => x_sel.M_fac p.1) (fun p => hx_det p.1)
  -- Split `D = (X, Z)` using `env_D_split_XZ_diffs` & `env_X_read_identities`!
  let pkt_X (w : Fin (k + r) × Rest) := pkt_D (Fin.castAdd (k + r) w.1, w.2)
  let pkt_Z (w : Fin (k + r) × Rest) := pkt_D (Fin.natAdd (k + r) w.1, w.2)
  let run_X (w : Fin (k + r) × Rest) := run_D (Fin.castAdd (k + r) w.1, w.2)
  let run_Z (w : Fin (k + r) × Rest) := run_D (Fin.natAdd (k + r) w.1, w.2)
  let arr_X := piMarkerState pkt_X
  let arr_Z := piMarkerState pkt_Z
  let rb_X : TwoBand.Calibration.Period.Original arr_X.R pr.a.δ pr.ta (fun w p d => (w, p, d))
      (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) := (family_of_runs run_X).choose
  let rb_Z : TwoBand.Calibration.Period.Original arr_Z.R pr.a.δ pr.ta (fun w p d => (w, p, d))
      (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) := (family_of_runs run_Z).choose
  let A_X : Env (arr_X.X × rb_X.U) := arr_X.A.prod rb_X.E
  let A_Z : Env (arr_Z.X × rb_Z.U) := arr_Z.A.prod rb_Z.E
  let η : ℝ := Real.exp (-((Real.log (l : ℝ)) ^ 4))
  let I₀ : Sector := sectorAt η 0
  let ε : ℝ := Real.exp (-((Real.log (l : ℝ)) ^ 2))
  let κ₀ : ℝ := Real.exp (pr.U.Z.t (l_sel, .inl (cand_sel l_sel)) + pr.θ)
  let denom : ℝ := (Fintype.card Rest : ℝ) * (pr.a.q : ℝ) * I₀.mass
  have hdenom_pos : 0 < denom :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr pr.a.hq)) I₀.mass_pos
  -- Reserve count and width `W_α α` and basal depth `d_α α`
  let c_res (α : Rest) : ℕ :=
    (Finset.univ.filter fun p : {p : Fin l // p ≠ p_sel} => (𝒜_const p.1).isRes (ord_const p.1 (α p)) = true).card
  have hc_res_le (α : Rest) : c_res α ≤ l := by
    have h1 := Finset.card_filter_le (s := (Finset.univ : Finset {p : Fin l // p ≠ p_sel}))
      (p := fun p => (𝒜_const p.1).isRes (ord_const p.1 (α p)) = true)
    have h2 : Fintype.card {p : Fin l // p ≠ p_sel} ≤ l := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
    exact h1.trans h2
  let W_α (α : Rest) : ℝ := pr.a.width (l ^ 100 - l ^ 2 * c_res α)
  let W_bar : ℝ := 𝔼 α : Rest, W_α α
  let d_α (α : Rest) : ℝ := (l : ℝ) ^ 6 + ∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (α p)
  let d_bar : ℝ := 𝔼 α : Rest, d_α α
  -- Earlier-level symbol function depending ONLY on `α : Rest`!
  let symRest (α : Rest) (j : Fin l) : Fin (k + 1) :=
    if h : levelOf l j = p_sel then 0
    else (𝒜_const (levelOf l j)).sym (ord_const (levelOf l j) (α ⟨levelOf l j, h⟩))
  -- Exact symbol & reserve-count identities on `pkt_X (i, α)` and `pkt_Z (i, α)`!
  have hX_sym_early (i : Fin (k + r)) (α : Rest) (j : Fin g₀) :
      (𝒜_full (levelOf l (levelOf l ⟨j.val, j.isLt.trans hg₀⟩))).sym
        (ord_full (levelOf l (levelOf l ⟨j.val, j.isLt.trans hg₀⟩))
          (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨j.val, j.isLt.trans hg₀⟩)))) =
      symRest α (levelOf l ⟨j.val, j.isLt.trans hg₀⟩) := by
    rw [levelOf_involutive]
    have hne : (⟨j.val, j.isLt.trans hg₀⟩ : Fin l) ≠ p_sel := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)
    dsimp only [symRest]
    rw [levelOf_involutive, dite_eq_right hne,
      updateAlph_sym_ne 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hne]
    congr 2; apply Fin.ext; simp [embed_D, insWord, hne, finCongr]
  have hZ_sym_early (i : Fin (k + r)) (α : Rest) (j : Fin g₀) :
      (𝒜_full (levelOf l (levelOf l ⟨j.val, j.isLt.trans hg₀⟩))).sym
        (ord_full (levelOf l (levelOf l ⟨j.val, j.isLt.trans hg₀⟩))
          (embed_D (Fin.natAdd (k + r) i, α) (levelOf l (levelOf l ⟨j.val, j.isLt.trans hg₀⟩)))) =
      symRest α (levelOf l ⟨j.val, j.isLt.trans hg₀⟩) := by
    rw [levelOf_involutive]
    have hne : (⟨j.val, j.isLt.trans hg₀⟩ : Fin l) ≠ p_sel := fun h => Nat.ne_of_lt j.isLt (congrArg Fin.val h)
    dsimp only [symRest]
    rw [levelOf_involutive, dite_eq_right hne,
      updateAlph_sym_ne 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hne]
    congr 2; apply Fin.ext; simp [embed_D, insWord, hne, finCongr]
  have hupd_sel : updateSize n_const p_sel N_full p_sel = N + (k_x + 1) := by
    dsimp only [updateSize]; rw [Function.update_self]
  have hembed_sel (x : Fin N) (α : Rest) :
      (finCongr hupd_sel) (embed_D (x, α) p_sel) = finSumFinEquiv (.inl x) := by
    dsimp only [embed_D, insWord]; rw [dite_eq_left rfl]; exact (finCongr hupd_sel).apply_symm_apply _
  have hX_sym_sel (i : Fin (k + r)) (α : Rest) :
      (𝒜_full (levelOf l l_sel)).sym (ord_full (levelOf l l_sel) (embed_D (Fin.castAdd (k + r) i, α) (levelOf l l_sel))) =
        if h : i.val < k then ⟨i.val + 1, by omega⟩ else 0 := by
    dsimp only [l_sel]; rw [levelOf_involutive]
    dsimp only [𝒜_full, ord_full]
    rw [updateAlph_sym_self 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)]
    change (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).sym ((finCongr hupd_sel) (embed_D (Fin.castAdd (k + r) i, α) p_sel)) = _
    rw [hembed_sel]; dsimp only [fullSelAlphabet]; rw [finSumFinEquiv.symm_apply_apply]
    change (if h : (Fin.castAdd (k + r) i).val < k then (⟨(Fin.castAdd (k + r) i).val + 1, by omega⟩ : Fin (k + 1)) else (0 : Fin (k + 1))) = _
    simp only [Fin.val_castAdd]
  have hZ_sym_sel (i : Fin (k + r)) (α : Rest) :
      (𝒜_full (levelOf l l_sel)).sym (ord_full (levelOf l l_sel) (embed_D (Fin.natAdd (k + r) i, α) (levelOf l l_sel))) = 0 := by
    dsimp only [l_sel]; rw [levelOf_involutive]
    dsimp only [𝒜_full, ord_full]
    rw [updateAlph_sym_self 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)]
    change (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).sym ((finCongr hupd_sel) (embed_D (Fin.natAdd (k + r) i, α) p_sel)) = 0
    rw [hembed_sel]; dsimp only [fullSelAlphabet]; rw [finSumFinEquiv.symm_apply_apply]
    change (if h : (Fin.natAdd (k + r) i).val < k then (⟨(Fin.natAdd (k + r) i).val + 1, by omega⟩ : Fin (k + 1)) else (0 : Fin (k + 1))) = 0
    exact dite_eq_right (by simp only [Fin.val_natAdd]; omega)
  have hX_cres (i : Fin (k + r)) (α : Rest) :
      (Finset.univ.filter fun p : Fin l => (𝒜_full p).isRes (ord_full p (embed_D (Fin.castAdd (k + r) i, α) p)) = true).card =
        c_res α := by
    have hnot_res_sel : (𝒜_full p_sel).isRes (ord_full p_sel (embed_D (Fin.castAdd (k + r) i, α) p_sel)) ≠ true := by
      dsimp only [𝒜_full, ord_full]
      rw [updateAlph_isRes_self 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)]
      change (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).isRes ((finCongr hupd_sel) (embed_D (Fin.castAdd (k + r) i, α) p_sel)) ≠ true
      rw [hembed_sel]; dsimp only [fullSelAlphabet]; rw [finSumFinEquiv.symm_apply_apply]
      change decide (k + r ≤ (Fin.castAdd (k + r) i).val) ≠ true
      rw [ne_eq, decide_eq_true_eq, Fin.val_castAdd]
      exact not_le.mpr i.isLt
    refine Finset.card_bij (fun p hp => ⟨p, ?_⟩) (fun p hp => ?_) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun p hp => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
    · rintro rfl; exact hnot_res_sel (Finset.mem_filter.mp hp).2
    · have hne : p ≠ p_sel := by rintro rfl; exact hnot_res_sel (Finset.mem_filter.mp hp).2
      have hr := (Finset.mem_filter.mp hp).2
      rw [updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hne] at hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      convert hr using 3; apply Fin.ext; simp [embed_D, insWord, hne, finCongr]
    · rw [updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) p.2]
      have hr := (Finset.mem_filter.mp hp).2
      convert hr using 3; apply Fin.ext; simp [embed_D, insWord, p.2, finCongr]
  -- Exact identity `W_bar = a.width (l^100) - D₀ * ∑_{p ≠ p_sel} (#res_p / n_p p)`!
  have ha_width_sub (m : ℕ) (hm : l ^ 2 * m ≤ l ^ 100) :
      pr.a.width (l ^ 100 - l ^ 2 * m) = pr.a.width (l ^ 100) - D₀ * (m : ℝ) := by
    unfold TreeAlphabet.width Width.start
    have hmul : (l ^ 100 - l ^ 2 * m) * tree.denom = l ^ 100 * tree.denom - m * (l ^ 2 * tree.denom) := by
      rw [Nat.sub_mul]; congr 1; ring
    have hle : m * (l ^ 2 * tree.denom) ≤ l ^ 100 * tree.denom := by
      calc m * (l ^ 2 * tree.denom) = (l ^ 2 * m) * tree.denom := by ring
        _ ≤ l ^ 100 * tree.denom := Nat.mul_le_mul_right _ hm
    rw [hmul, Nat.cast_sub hle, sub_mul]
    dsimp only [D₀, thmCD0]
    push_cast; ring
  have hW_bar_eq :
      W_bar = pr.a.width (l ^ 100) -
        D₀ * ∑ p ∈ Finset.univ.erase p_sel,
          (((Finset.univ.filter fun c : Fin (n_const p) => (𝒜_const p).isRes (ord_const p c) = true).card : ℝ) /
            (n_const p : ℝ)) := by
    have hpt (α : Rest) : W_α α = pr.a.width (l ^ 100) - D₀ * (c_res α : ℝ) :=
      ha_width_sub (c_res α) ((Nat.mul_le_mul_left _ (hc_res_le α)).trans (by
        have : l ^ 2 * l = l ^ 3 := by ring
        rw [this]; exact Nat.pow_le_pow_right hl_pos (by norm_num)))
    dsimp only [W_bar]
    simp_rw [hpt]
    rw [Finset.expect_sub_distrib, Finset.expect_const (by simp), ← Finset.mul_expect]
    congr 2
    have hboole (α : Rest) : (c_res α : ℝ) =
        ∑ p : {p : Fin l // p ≠ p_sel}, if (𝒜_const p.1).isRes (ord_const p.1 (α p)) = true then (1 : ℝ) else 0 := by
      dsimp only [c_res]; rw [Finset.sum_boole]
    simp_rw [hboole]
    rw [Finset.expect_sum_comm]
    refine (Finset.sum_bij (fun p _ => p.1) (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun p hp => ⟨⟨p, (Finset.mem_erase.mp hp).1⟩, Finset.mem_univ _, rfl⟩) (fun p _ => ?_))
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
    let f_p (c : Fin (n_const p.1)) : ℝ := if (𝒜_const p.1).isRes (ord_const p.1 c) = true then 1 else 0
    have hnp_pos : (0 : ℝ) < (n_const p.1 : ℝ) :=
      Nat.cast_pos.mpr ((Fintype.card_pos_iff.mpr inferInstance).trans_eq (Fintype.card_fin _))
    have hcard_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_c : (∑ α : Rest, f_p (α p)) = ((Fintype.card Rest : ℝ) / (n_const p.1 : ℝ)) * ∑ c : Fin (n_const p.1), f_p c := by
      let y (q : {p : Fin l // p ≠ p_sel}) (c : Fin (n_const q.1)) : ℝ := if h : q = p then f_p (h ▸ c) else 1
      have hterm (α : Rest) : ∏ q : {p : Fin l // p ≠ p_sel}, y q (α q) = f_p (α p) := by
        rw [Finset.prod_eq_single p]
        · simp [y]
        · intro q _ hqp; simp [y, hqp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hps : (∑ α : Rest, f_p (α p)) = ∏ q : {p : Fin l // p ≠ p_sel}, ∑ c : Fin (n_const q.1), y q c := by
        simp_rw [← hterm]; exact (Fintype.prod_sum y).symm
      rw [hps, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
      have hp_fac : ∑ c : Fin (n_const p.1), y p c = ∑ c : Fin (n_const p.1), f_p c := by simp [y]
      have hother : ∏ q ∈ Finset.univ.erase p, ∑ c : Fin (n_const q.1), y q c =
          (Fintype.card Rest : ℝ) / (n_const p.1 : ℝ) := by
        have h1 : ∏ q ∈ Finset.univ.erase p, ∑ c : Fin (n_const q.1), y q c =
            ∏ q ∈ Finset.univ.erase p, (n_const q.1 : ℝ) :=
          Finset.prod_congr rfl fun q hq => by simp [y, (Finset.mem_erase.mp hq).1]
        rw [h1, Fintype.card_pi, Nat.cast_prod]
        simp_rw [Fintype.card_fin]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), mul_div_cancel_left₀ _ hnp_pos.ne']
      rw [hp_fac, hother, mul_comm]
    change (∑ α : Rest, f_p (α p)) / (Fintype.card Rest : ℝ) = _
    rw [hsum_c]
    have hfsum : (∑ c : Fin (n_const p.1), f_p c) =
        ((Finset.univ.filter fun c : Fin (n_const p.1) => (𝒜_const p.1).isRes (ord_const p.1 c) = true).card : ℝ) := by
      dsimp only [f_p]; rw [Finset.sum_boole]
    rw [hfsum, div_mul_eq_mul_div, div_div, mul_comm (n_const p.1 : ℝ), ← div_div,
      mul_div_cancel_left₀ _ hcard_pos.ne']
  -- Leaf & primed signals + typing
  let x_leaf (i : Fin (k + r)) (α : Rest) (p : LeafPath tree) (d : Fin pr.a.q) (w : arr_X.X × rb_X.U) : 𝓞 K :=
    ((pkt_X (i, α)).R (p, d)).z (w.1 (i, α))
  let z_leaf (i : Fin (k + r)) (α : Rest) (p : LeafPath tree) (d : Fin pr.a.q) (w : arr_Z.X × rb_Z.U) : 𝓞 K :=
    ((pkt_Z (i, α)).R (p, d)).z (w.1 (i, α))
  have hsec_X (w : Fin (k + r) × Rest) (p : LeafPath tree) (d : Fin pr.a.q) :
      ((pkt_X w).R (p, d)).I = pr.ta.leafSec p := by
    have hpres : ∀ (rs : List (CorrectedRoute pr.U (LeafPath tree × Fin pr.a.q)))
        (cur : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin pr.a.q)),
        (cur.R (p, d)).I = pr.ta.leafSec p → ((finishAt rs cur).R (p, d)).I = pr.ta.leafSec p := by
      intro rs; induction rs with
      | nil => intro cur h; exact h
      | cons r0 rs ih => intro cur h; exact ih (r0.endAt cur) ((r0.result_sector r0.order cur _).trans h)
    exact hpres _ _ rfl
  have hsec_Z (w : Fin (k + r) × Rest) (p : LeafPath tree) (d : Fin pr.a.q) :
      ((pkt_Z w).R (p, d)).I = pr.ta.leafSec p := by
    have hpres : ∀ (rs : List (CorrectedRoute pr.U (LeafPath tree × Fin pr.a.q)))
        (cur : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin pr.a.q)),
        (cur.R (p, d)).I = pr.ta.leafSec p → ((finishAt rs cur).R (p, d)).I = pr.ta.leafSec p := by
      intro rs; induction rs with
      | nil => intro cur h; exact h
      | cons r0 rs ih => intro cur h; exact ih (r0.endAt cur) ((r0.result_sector r0.order cur _).trans h)
    exact hpres _ _ rfl
  have hx_leaf_typed (i : Fin (k + r)) (α : Rest) (p : LeafPath tree) (d : Fin pr.a.q) :
      A_X.Typed (pr.ta.leafSec p) (x_leaf i α p d) := fun _ _ h =>
    ((pkt_X (i, α)).R (p, d)).typed ((hsec_X (i, α) p d).symm ▸ h.1 (i, α))
  have hz_leaf_typed (i : Fin (k + r)) (α : Rest) (p : LeafPath tree) (d : Fin pr.a.q) :
      A_Z.Typed (pr.ta.leafSec p) (z_leaf i α p d) := fun _ _ h =>
    ((pkt_Z (i, α)).R (p, d)).typed ((hsec_Z (i, α) p d).symm ▸ h.1 (i, α))
  let x_prime (i : Fin (k + r)) (α : Rest) (d : Fin pr.a.q) (w : arr_X.X × rb_X.U) : 𝓞 K :=
    ∑ β : Rest, M_rest α β * rb_X.out w ((i, β), d)
  let z_prime (i : Fin (k + r)) (α : Rest) (d : Fin pr.a.q) (w : arr_Z.X × rb_Z.U) : 𝓞 K :=
    ∑ β : Rest, M_rest α β * rb_Z.out w ((i, β), d)
  have hx_prime_typed (i : Fin (k + r)) (α : Rest) (d : Fin pr.a.q) :
      A_X.Typed I₀ (x_prime i α d) := fun _ _ h =>
    Finset.sum_congr rfl fun β _ => congrArg (M_rest α β * ·) (congrFun (rb_X.typed h) ((i, β), d))
  have hz_prime_typed (i : Fin (k + r)) (α : Rest) (d : Fin pr.a.q) :
      A_Z.Typed I₀ (z_prime i α d) := fun _ _ h =>
    Finset.sum_congr rfl fun β _ => congrArg (M_rest α β * ·) (congrFun (rb_Z.typed h) ((i, β), d))
  -- Coordinate norm bounds `≤ exp (G^105)` on leaf & primed signals!
  have hx_leaf_norm (i : Fin (k + r)) (α : Rest) (p : LeafPath tree) (d : Fin pr.a.q)
      (w : arr_X.X × rb_X.U) (ρ : K →+* ℂ) : ‖ρ (x_leaf i α p d w : K)‖ ≤ Real.exp ((l : ℝ) ^ 105) :=
    thmC_leaf_norm_le pr hsub_sum_le hdisj (Finset.card_filter_le _ _ |>.trans (by simp)) hg₀ cand_sel _ p d _ ρ
  have hz_leaf_norm (i : Fin (k + r)) (α : Rest) (p : LeafPath tree) (d : Fin pr.a.q)
      (w : arr_Z.X × rb_Z.U) (ρ : K →+* ℂ) : ‖ρ (z_leaf i α p d w : K)‖ ≤ Real.exp ((l : ℝ) ^ 105) :=
    thmC_leaf_norm_le pr hsub_sum_le hdisj (Finset.card_filter_le _ _ |>.trans (by simp)) hg₀ cand_sel _ p d _ ρ
  have hM_rest_norm (α β : Rest) (ρ : K →+* ℂ) :
      ‖ρ (M_rest α β : K)‖ ≤ Real.exp ((l : ℝ) * Real.log (max 1 (thmCBH pr))) := by
    dsimp only [M_rest, Matrix.of_apply]
    rw [RingOfIntegers.coe_eq_algebraMap, map_prod, map_prod, norm_prod]
    have hprod_le : (∏ p : {p : Fin l // p ≠ p_sel}, ‖ρ (algebraMap (𝓞 K) K (x_sel.M_fac p.1 (α p) (β p)))‖) ≤
        (max 1 (thmCBH pr)) ^ (Fintype.card {p : Fin l // p ≠ p_sel}) := by
      calc ∏ p : {p : Fin l // p ≠ p_sel}, ‖ρ (algebraMap (𝓞 K) K (x_sel.M_fac p.1 (α p) (β p)))‖
          ≤ ∏ _p : {p : Fin l // p ≠ p_sel}, max 1 (thmCBH pr) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => (hx_bd p.1 (α p) (β p) ρ).trans (le_max_right _ _)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
    have hcard_le : Fintype.card {p : Fin l // p ≠ p_sel} ≤ l := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
    refine hprod_le.trans ((pow_le_pow_right₀ (le_max_left _ _) hcard_le).trans_eq ?_)
    rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  have hcard_Rest_le : (Fintype.card Rest : ℝ) ≤ Real.exp ((l : ℝ) * Real.log (max 1 (N_full : ℝ))) := by
    have hcard_eq : Fintype.card Rest = N_full ^ (Fintype.card {p : Fin l // p ≠ p_sel}) := by
      dsimp only [Rest]; rw [Fintype.card_pi]; simp [n_const]
    have hcard_le : Fintype.card {p : Fin l // p ≠ p_sel} ≤ l := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
    rw [hcard_eq, Nat.cast_pow]
    have h1 : (N_full : ℝ) ^ (Fintype.card {p : Fin l // p ≠ p_sel}) ≤ (max 1 (N_full : ℝ)) ^ l :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hcard_le)
    refine h1.trans_eq ?_
    rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  have hsub_sum_any (sym : Fin l → Fin (k + 1)) :
      (∑ p : LeafPath tree, subNominalLength pr.U sym (g₀ + 1) hg₀ p) / (pr.e : ℝ) ≤ (l : ℝ) ^ 3 := by
    have hpt (p : LeafPath tree) :
        subNominalLength pr.U sym (g₀ + 1) hg₀ p =
          oldNominalLen pr.U sym g₀ hg₀ p +
            if h : 0 < (sym l_sel).val then
              leafWeight slots ⟨(sym l_sel).val - 1, by have := (sym l_sel).isLt; omega⟩ p
            else 0 := by
      rw [subNominalLength_selected_decomp (actSlots slots) (actSlots_disj slots hdisj) pr.U sym hg₀ p]
      congr 1; split_ifs with h
      · exact leafWeight_actSlots slots _ p
      · rfl
    simp_rw [hpt, Finset.sum_add_distrib]
    have hold : (∑ p : LeafPath tree, oldNominalLen pr.U sym g₀ hg₀ p) ≤ (tree.numLeaves : ℝ) * (l : ℝ) ^ 2 := by
      calc ∑ p : LeafPath tree, oldNominalLen pr.U sym g₀ hg₀ p
          ≤ ∑ _p : LeafPath tree, (l : ℝ) ^ 2 := Finset.sum_le_sum fun p _ => pr.hsub_old_le g₀ hg₀ sym p
        _ = (tree.numLeaves : ℝ) * (l : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, LeafPath.card_eq_numLeaves, nsmul_eq_mul]
    have hcurr :
        (∑ p : LeafPath tree, if h : 0 < (sym l_sel).val then
          leafWeight slots ⟨(sym l_sel).val - 1, by have := (sym l_sel).isLt; omega⟩ p else 0) ≤
        ∑ i : Fin k, rowWeight slots i := by
      by_cases h : 0 < (sym l_sel).val
      · simp only [h, ↓reduceDIte]
        exact Finset.single_le_sum (f := fun i : Fin k => rowWeight slots i)
          (fun i _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun u _ => by
            split_ifs; exact (slots u).band.len_pos.le; exact le_rfl) (Finset.mem_univ _)
      · simp only [h, ↓reduceDIte, Finset.sum_const_zero]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun u _ => by
          split_ifs; exact (slots u).band.len_pos.le; exact le_rfl
    have he_r : (pr.e : ℝ) = (Module.finrank ℚ K : ℝ) := congrArg Nat.cast pr.he_eq
    rw [he_r]
    exact (div_le_div_of_nonneg_right (add_le_add hold hcurr) (Nat.cast_nonneg _)).trans hsub_sum_le
  have hx_prime_norm (i : Fin (k + r)) (α : Rest) (d : Fin pr.a.q) (w : arr_X.X × rb_X.U) (ρ : K →+* ℂ) :
      ‖ρ (x_prime i α d w : K)‖ ≤ Real.exp ((l : ℝ) ^ 105) := by
    obtain ⟨e_X, _, _, hout_X, _⟩ := (family_of_runs run_X).choose_spec
    dsimp only [x_prime]
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm (β : Rest) :
        ‖ρ (algebraMap (𝓞 K) K (M_rest α β * rb_X.out w ((i, β), d)))‖ ≤
          Real.exp ((l : ℝ) * Real.log (max 1 (thmCBH pr)) + (l : ℝ) ^ 102 + (l : ℝ) ^ 3 + pr.R_sh) := by
      have hout1 : rb_X.out w ((i, β), d) = ((run_X (i, β)).y (w.1 (i, β), e_X w.2 (i, β))).coeff d :=
        hout_X w (i, β) d
      rw [map_mul, map_mul, norm_mul, hout1]
      let c_i : ℕ := (Finset.univ.filter fun p : Fin l =>
        (𝒜_full p).isRes (ord_full p (embed_D (Fin.castAdd (k + r) i, β) p)) = true).card
      have hc_i_le : c_i ≤ l :=
        (Finset.card_filter_le (Finset.univ : Finset (Fin l)) _).trans_eq (Fintype.card_fin l)
      let sym_β (j : Fin l) : Fin (k + 1) :=
        (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (embed_D (Fin.castAdd (k + r) i, β) (levelOf l j)))
      have hrb := (thmC_canonRun_spec pr (pkt_X (i, β))
        (exists_canonRun pr c_i hc_i_le (g₀ + 1) hg₀ cand_sel sym_β)).2 c_i hc_i_le (g₀ + 1) hg₀ cand_sel sym_β rfl
        (w.1 (i, β), e_X w.2 (i, β)) d ρ
      have hw := (pr.ha_wide c_i hc_i_le).2
      have hsub := hsub_sum_any sym_β
      have hrb' : ‖ρ (((run_X (i, β)).y (w.1 (i, β), e_X w.2 (i, β))).coeff d : K)‖ ≤
          Real.exp ((l : ℝ) ^ 102 + (l : ℝ) ^ 3 + pr.R_sh) :=
        hrb.trans (Real.exp_le_exp.mpr (by linarith only [hw, hsub]))
      exact (mul_le_mul (hM_rest_norm α β ρ) hrb' (norm_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    refine (Finset.sum_le_sum fun β _ => hterm β).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard_Rest_le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hnb := pr.hnorm_bd
    have h2C : 0 ≤ Real.log (2 * max 1 (pr.a.C + pr.a.B)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ max 1 (pr.a.C + pr.a.B) := le_max_left _ _; linarith only [this])
    have hprod_nn : 0 ≤ productError tree k pr.e (l : ℝ) := by unfold productError; positivity
    dsimp only [N_full, N, k_x, thmCBH] at hnb ⊢
    linarith only [hnb, h2C, hprod_nn]
  have hz_prime_norm (i : Fin (k + r)) (α : Rest) (d : Fin pr.a.q) (w : arr_Z.X × rb_Z.U) (ρ : K →+* ℂ) :
      ‖ρ (z_prime i α d w : K)‖ ≤ Real.exp ((l : ℝ) ^ 105) := by
    obtain ⟨e_Z, _, _, hout_Z, _⟩ := (family_of_runs run_Z).choose_spec
    dsimp only [z_prime]
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm (β : Rest) :
        ‖ρ (algebraMap (𝓞 K) K (M_rest α β * rb_Z.out w ((i, β), d)))‖ ≤
          Real.exp ((l : ℝ) * Real.log (max 1 (thmCBH pr)) + (l : ℝ) ^ 102 + (l : ℝ) ^ 3 + pr.R_sh) := by
      have hout1 : rb_Z.out w ((i, β), d) = ((run_Z (i, β)).y (w.1 (i, β), e_Z w.2 (i, β))).coeff d :=
        hout_Z w (i, β) d
      rw [map_mul, map_mul, norm_mul, hout1]
      let c_i : ℕ := (Finset.univ.filter fun p : Fin l =>
        (𝒜_full p).isRes (ord_full p (embed_D (Fin.natAdd (k + r) i, β) p)) = true).card
      have hc_i_le : c_i ≤ l :=
        (Finset.card_filter_le (Finset.univ : Finset (Fin l)) _).trans_eq (Fintype.card_fin l)
      let sym_β (j : Fin l) : Fin (k + 1) :=
        (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (embed_D (Fin.natAdd (k + r) i, β) (levelOf l j)))
      have hrb := (thmC_canonRun_spec pr (pkt_Z (i, β))
        (exists_canonRun pr c_i hc_i_le (g₀ + 1) hg₀ cand_sel sym_β)).2 c_i hc_i_le (g₀ + 1) hg₀ cand_sel sym_β rfl
        (w.1 (i, β), e_Z w.2 (i, β)) d ρ
      have hw := (pr.ha_wide c_i hc_i_le).2
      have hsub := hsub_sum_any sym_β
      have hrb' : ‖ρ (((run_Z (i, β)).y (w.1 (i, β), e_Z w.2 (i, β))).coeff d : K)‖ ≤
          Real.exp ((l : ℝ) ^ 102 + (l : ℝ) ^ 3 + pr.R_sh) :=
        hrb.trans (Real.exp_le_exp.mpr (by linarith only [hw, hsub]))
      exact (mul_le_mul (hM_rest_norm α β ρ) hrb' (norm_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    refine (Finset.sum_le_sum fun β _ => hterm β).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard_Rest_le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hnb := pr.hnorm_bd
    have h2C : 0 ≤ Real.log (2 * max 1 (pr.a.C + pr.a.B)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ max 1 (pr.a.C + pr.a.B) := le_max_left _ _; linarith only [this])
    have hprod_nn : 0 ≤ productError tree k pr.e (l : ℝ) := by unfold productError; positivity
    dsimp only [N_full, N, k_x, thmCBH] at hnb ⊢
    linarith only [hnb, h2C, hprod_nn]
  -- Old-marker metadata from `subOldBandNom_properties`!
  let OldIdx (α : Rest) (p : LeafPath tree) : Type := SubOldIdx pr.U (symRest α) g₀ hg₀ p
  let old_g (α : Rest) (p : LeafPath tree) (o : OldIdx α p) : Gal(K/ℚ) :=
    subOldGal pr.U (symRest α) g₀ hg₀ p o
  let old_D_nom (α : Rest) (p : LeafPath tree) (o : OldIdx α p) : Band :=
    subOldBandNom pr.U cand_sel (symRest α) g₀ hg₀ p o
  let ℓ_old (α : Rest) (p : LeafPath tree) : ℝ := oldNominalLen pr.U (symRest α) g₀ hg₀ p
  have hold_props := subOldBandNom_properties (actSlots slots) pr.U cand_sel hg₀
    (actSlots_lo_nonneg slots pr.U) pr.hslot_len pr.hgap_sh
  obtain ⟨allOld_raw, hallOld_raw_mem, hallOld_raw_card⟩ := hold_props.2.2
  let allOldBands : Finset Band := allOld_raw.filter fun D =>
    κ₀ * Real.exp (l : ℝ) ≤ D.lo ∧ D.len ≤ ((k : ℝ) + 2) * (Real.log (l : ℝ)) ^ 8
  have hC_old_pieces (p : LeafPath tree) (j_e : Fin pr.e) :
      ((pr.U.Z.P (p, j_e)).pieces pr.e k).card ≤
        (1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s).card) + k * pr.e :=
    tilingPlan_pieces_card_le pr.U.Z.actual (p, j_e)
  have hallOld_card : (allOldBands.card : ℝ) ≤ (l : ℝ) ^ 10 := by
    have h1 : (allOldBands.card : ℝ) ≤ (allOld_raw.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have h2 : ((g₀ + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hg₀
    have hsum_le :
        (∑ p : LeafPath tree, ∑ j_e : Fin pr.e,
          ((((pr.U.Z.P (p, j_e)).pieces pr.e k).card : ℝ) +
            ∑ s : Fin (k + 1), ((patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card : ℝ))) ≤
        1 + ∑ p : LeafPath tree, ∑ j_e : Fin pr.e,
          (((1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s).card) +
            k * pr.e + ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card : ℕ) : ℝ) := by
      refine le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j_e _ => ?_) (le_add_of_nonneg_left zero_le_one)
      have hnat : ((pr.U.Z.P (p, j_e)).pieces pr.e k).card +
            ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card ≤
          (1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s).card) +
            k * pr.e + ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card :=
        Nat.add_le_add_right (hC_old_pieces p j_e) _
      have hreal : (((pr.U.Z.P (p, j_e)).pieces pr.e k).card +
            ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card : ℕ) ≤
          (((1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s).card) +
            k * pr.e + ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_add, Nat.cast_sum] using hreal
    have hraw : (allOld_raw.card : ℝ) ≤
        ((g₀ + 1 : ℕ) : ℝ) * ∑ p : LeafPath tree, ∑ j_e : Fin pr.e,
          ((((pr.U.Z.P (p, j_e)).pieces pr.e k).card : ℝ) +
            ∑ s : Fin (k + 1), ((patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card : ℝ)) := by
      simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_add] using hallOld_raw_card
    refine (h1.trans hraw).trans ?_
    calc ((g₀ + 1 : ℕ) : ℝ) * _ ≤ (l : ℝ) * _ :=
          mul_le_mul h2 hsum_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) hG_pos.le
      _ ≤ (l : ℝ) ^ 10 := by
          have hbd := pr.hallOld_card_bd
          push_cast at hbd ⊢
          exact hbd
  have hOldIdx_card_le (α : Rest) (p : LeafPath tree) :
      (Fintype.card (OldIdx α p) : ℝ) ≤
        (l : ℝ) * (1 + ∑ q : LeafPath tree, ∑ j_e : Fin pr.e,
          ((1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots pr.σ (actSlots slots) (q, j_e) s).card) +
            k * pr.e + ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (q, j_e) s.val).card : ℝ)) := by
    have hcard_eq : Fintype.card (OldIdx α p) =
        (g₀ + 1) * (∑ j_e : Fin pr.e, ((pr.U.Z.P (p, j_e)).pieces pr.e k).card) +
        ∑ j : Fin g₀, ∑ j_e : Fin pr.e,
          (patternOfSlots pr.σ (actSlots slots) (p, j_e) (symRest α (levelOf l ⟨j.val, j.isLt.trans hg₀⟩)).val).card := by
      dsimp only [OldIdx, SubOldIdx]
      rw [Fintype.card_sum]
      congr 1
      · simp_rw [Fintype.card_sigma, Fintype.card_coe]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · simp_rw [Fintype.card_sigma, Fintype.card_coe]
    have hpat_le (j : Fin g₀) (j_e : Fin pr.e) :
        (patternOfSlots pr.σ (actSlots slots) (p, j_e) (symRest α (levelOf l ⟨j.val, j.isLt.trans hg₀⟩)).val).card ≤
          ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card :=
      Finset.single_le_sum (f := fun s : Fin (k + 1) => (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hsum_j :
        (∑ j : Fin g₀, ∑ j_e : Fin pr.e,
          (patternOfSlots pr.σ (actSlots slots) (p, j_e) (symRest α (levelOf l ⟨j.val, j.isLt.trans hg₀⟩)).val).card) ≤
        (g₀ + 1) * ∑ j_e : Fin pr.e, ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card := by
      calc _ ≤ ∑ _j : Fin g₀, ∑ j_e : Fin pr.e, ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j_e _ => hpat_le j j_e
        _ = g₀ * _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ (g₀ + 1) * _ := Nat.mul_le_mul_right _ (Nat.le_succ g₀)
    have htot_nat : Fintype.card (OldIdx α p) ≤
        l * (1 + ∑ q : LeafPath tree, ∑ j_e : Fin pr.e,
          (((1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots pr.σ (actSlots slots) (q, j_e) s).card) +
            k * pr.e) + ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (q, j_e) s.val).card)) := by
      have h1 : Fintype.card (OldIdx α p) ≤
          (g₀ + 1) * ∑ j_e : Fin pr.e, (((pr.U.Z.P (p, j_e)).pieces pr.e k).card +
            ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card) := by
        rw [hcard_eq, Finset.sum_add_distrib, Nat.mul_add]
        exact Nat.add_le_add_left hsum_j _
      have h2 : ∑ j_e : Fin pr.e, (((pr.U.Z.P (p, j_e)).pieces pr.e k).card +
            ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card) ≤
          ∑ q : LeafPath tree, ∑ j_e : Fin pr.e,
            (((1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots pr.σ (actSlots slots) (q, j_e) s).card) +
              k * pr.e) + ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (q, j_e) s.val).card) := by
        refine (Finset.sum_le_sum fun j_e _ => Nat.add_le_add_right (hC_old_pieces p j_e) _).trans ?_
        exact Finset.single_le_sum
          (f := fun q : LeafPath tree => ∑ j_e : Fin pr.e,
            (((1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots pr.σ (actSlots slots) (q, j_e) s).card) +
              k * pr.e) + ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (q, j_e) s.val).card))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      exact h1.trans (Nat.mul_le_mul hg₀ (h2.trans (Nat.le_add_left _ 1)))
    have hcast : (Fintype.card (OldIdx α p) : ℝ) ≤
        ((l * (1 + ∑ q : LeafPath tree, ∑ j_e : Fin pr.e,
          (((1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots pr.σ (actSlots slots) (q, j_e) s).card) +
            k * pr.e) + ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (q, j_e) s.val).card)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr htot_nat
    push_cast at hcast ⊢
    exact hcast
  have hold_dmin (α : Rest) (p : LeafPath tree) (o : OldIdx α p) : pr.d_min ≤ (old_D_nom α p o).len := by
    cases o with
    | inl x =>
      rcases x with ⟨j, j_e, ⟨fi, hfi⟩⟩
      dsimp only [old_D_nom, subOldBandNom]
      have hw_bd := (pr.U.Z.P (p, j_e)).piece_bounds pr.U.Z.placed.degree le_rfl fi hfi
      rw [logBand_len _ hw_bd.1 le_rfl, mul_zero, add_zero]
      exact (le_min pr.hSR.cut pr.hSR.run).trans (pr.U.Z.widths ⟨(p, j_e), ⟨fi, hfi⟩⟩).1
    | inr x =>
      rcases x with ⟨j, j_e, ⟨D, hD⟩⟩
      dsimp only [old_D_nom, subOldBandNom]
      rw [Band.len_scale, Band.len_scale]
      exact pr.hSR.raw (p, j_e) _ (Nat.le_of_lt_succ (symRest α _).isLt) D hD
  -- Explicit `Test` definitions matching `CalibratedSystem` AND exact equality with `(Period.before ...).pull fst`!
  let T_old_marks_X : Test K A_X :=
    ∑ i : Fin (k + r), ∑ α : Rest, ∑ p : LeafPath tree, ∑ d : Fin pr.a.q, ∑ o : OldIdx α p,
      Test.win (Win.marker (pr.ta.leafSec p)
        (fun w => (runAut (old_g α p o)) (x_leaf i α p d w))
        (fun _ _ h => congrArg (runAut (old_g α p o)) (hx_leaf_typed i α p d h)))
        (enlargeBand ε (Real.exp_pos _).le (old_D_nom α p o)) ((l : ℝ) ^ 300)
  let T_curr_marks_X : Test K A_X :=
    ∑ i : Fin k, ∑ α : Rest, ∑ p : LeafPath tree, ∑ d : Fin pr.a.q,
      ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked i p = true),
        Test.win (Win.marker (pr.ta.leafSec p)
          (fun w => (runAut (slots u).g) (x_leaf (Fin.castAdd r i) α p d w))
          (fun _ _ h => congrArg (runAut (slots u).g) (hx_leaf_typed (Fin.castAdd r i) α p d h)))
          (enlargeBand ε (Real.exp_pos _).le (((slots u).band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos))
          ((l : ℝ) ^ 300)
  let T_marks_Z : Test K A_Z :=
    ∑ i : Fin (k + r), ∑ α : Rest, ∑ p : LeafPath tree, ∑ d : Fin pr.a.q, ∑ o : OldIdx α p,
      Test.win (Win.marker (pr.ta.leafSec p)
        (fun w => (runAut (old_g α p o)) (z_leaf i α p d w))
        (fun _ _ h => congrArg (runAut (old_g α p o)) (hz_leaf_typed i α p d h)))
        (enlargeBand ε (Real.exp_pos _).le (old_D_nom α p o)) ((l : ℝ) ^ 300)
  -- Helper: `SubOldIdx` transport when two symbol functions agree at all `j : Fin g₀`.
  have hsum_old_agree :
      ∀ {Z : Type} [AddCommMonoid Z] (sym₁ sym₂ : Fin l → Fin (k + 1)) (p : LeafPath tree)
        (f : Marker K → Z),
        (∀ j : Fin g₀, sym₁ (levelOf l ⟨j.val, j.isLt.trans hg₀⟩) = sym₂ (levelOf l ⟨j.val, j.isLt.trans hg₀⟩)) →
        (∑ o : SubOldIdx pr.U sym₁ g₀ hg₀ p,
          f ⟨(runAut (subOldGal pr.U sym₁ g₀ hg₀ p o)).toRingHom,
            enlargeBand ε (Real.exp_pos _).le (subOldBandNom pr.U cand_sel sym₁ g₀ hg₀ p o)⟩) =
        ∑ o : SubOldIdx pr.U sym₂ g₀ hg₀ p,
          f ⟨(runAut (subOldGal pr.U sym₂ g₀ hg₀ p o)).toRingHom,
            enlargeBand ε (Real.exp_pos _).le (subOldBandNom pr.U cand_sel sym₂ g₀ hg₀ p o)⟩ := by
    intro Z _ sym₁ sym₂ p f hagree
    unfold SubOldIdx
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    congr 1
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j_e _ => ?_
    have hj := hagree j
    dsimp only [subOldGal, subOldBandNom]
    let g_sum (b : Band) : Z :=
      f ⟨(runAut (pr.σ j_e)).toRingHom,
        enlargeBand ε (Real.exp_pos _).le
          ((b.scale (Real.exp (pr.U.Z.t (levelOf l ⟨j.val, j.isLt.trans hg₀⟩, Sum.inl (cand_sel (levelOf l ⟨j.val, j.isLt.trans hg₀⟩))) + pr.θ))
            (Real.exp_pos _)).scale p.share p.share_pos)⟩
    change (∑ y : { b // b ∈ _ }, g_sum y.1) = (∑ y : { b // b ∈ _ }, g_sum y.1)
    rw [Finset.sum_coe_sort _ g_sum, Finset.sum_coe_sort _ g_sum, hj]
  have hbefore_X_eq : (TwoBand.Calibration.Period.before arr_X.R ((l : ℝ) ^ 300)).pull Env.local_fst =
      T_old_marks_X + T_curr_marks_X := by
    unfold TwoBand.Calibration.Period.before
    rw [map_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hcell (i : Fin (k + r)) (α : Rest) :
        (∑ pd : LeafPath tree × Fin pr.a.q, ((arr_X.R ((i, α), pd)).original ((l : ℝ) ^ 300)).pull Env.local_fst) =
        (∑ p : LeafPath tree, ∑ d : Fin pr.a.q, ∑ o : OldIdx α p,
          Test.win (Win.marker (pr.ta.leafSec p)
            (fun w => (runAut (old_g α p o)) (x_leaf i α p d w))
            (fun _ _ h => congrArg (runAut (old_g α p o)) (hx_leaf_typed i α p d h)))
            (enlargeBand ε (Real.exp_pos _).le (old_D_nom α p o)) ((l : ℝ) ^ 300)) +
        if h : i.val < k then
          ∑ p : LeafPath tree, ∑ d : Fin pr.a.q,
            ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked ⟨i.val, h⟩ p = true),
              Test.win (Win.marker (pr.ta.leafSec p)
                (fun w => (runAut (slots u).g) (x_leaf i α p d w))
                (fun _ _ h' => congrArg (runAut (slots u).g) (hx_leaf_typed i α p d h')))
                (enlargeBand ε (Real.exp_pos _).le (((slots u).band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos))
                ((l : ℝ) ^ 300)
        else 0 := by
      rw [Fintype.sum_prod_type]
      have hpd (p : LeafPath tree) (d : Fin pr.a.q) :
          ((arr_X.R ((i, α), (p, d))).original ((l : ℝ) ^ 300)).pull Env.local_fst =
          (∑ o : OldIdx α p,
            Test.win (Win.marker (pr.ta.leafSec p)
              (fun w => (runAut (old_g α p o)) (x_leaf i α p d w))
              (fun _ _ h => congrArg (runAut (old_g α p o)) (hx_leaf_typed i α p d h)))
              (enlargeBand ε (Real.exp_pos _).le (old_D_nom α p o)) ((l : ℝ) ^ 300)) +
          if h : i.val < k then
            ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked ⟨i.val, h⟩ p = true),
              Test.win (Win.marker (pr.ta.leafSec p)
                (fun w => (runAut (slots u).g) (x_leaf i α p d w))
                (fun _ _ h' => congrArg (runAut (slots u).g) (hx_leaf_typed i α p d h')))
                (enlargeBand ε (Real.exp_pos _).le (((slots u).band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos))
                ((l : ℝ) ^ 300)
          else 0 := by
        let mkTest (mk : Marker K) : Test K A_X :=
          Test.win (Win.marker (pr.ta.leafSec p)
            (fun w => mk.g (x_leaf i α p d w))
            (fun _ _ h => congrArg mk.g (hx_leaf_typed i α p d h))) mk.D ((l : ℝ) ^ 300)
        have horig : ((arr_X.R ((i, α), (p, d))).original ((l : ℝ) ^ 300)).pull Env.local_fst =
            ∑ z : Fin ((pkt_X (i, α)).R (p, d)).n, mkTest (((pkt_X (i, α)).R (p, d)).old z) := by
          unfold TwoBand.Calibration.Period.Row.original TwoBand.Calibration.Period.stack
          rw [map_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold TwoBand.Calibration.Period.test mkTest
          have hmk : ∀ (I₁ : Sector) (_ : I₁ = pr.ta.leafSec p) (f : arr_X.X × rb_X.U → 𝓞 K)
              (hf₁ : A_X.Typed I₁ f) (hf₂ : A_X.Typed (pr.ta.leafSec p) f) (D : Band),
              Test.win (Win.marker I₁ f hf₁) D ((l : ℝ) ^ 300) =
              Test.win (Win.marker (pr.ta.leafSec p) f hf₂) D ((l : ℝ) ^ 300) := by
            rintro _ rfl _ _ _ _; rfl
          exact hmk ((pkt_X (i, α)).R (p, d)).I (hsec_X (i, α) p d) _ _ _ _
        rw [horig]
        have hsp := sum_subprogram_markers_split (actSlots slots) (actSlots_disj slots hdisj) pr.U
          pr.a pr.ta
          (l ^ 100 - l ^ 2 * (Finset.univ.filter fun q : Fin l =>
            (𝒜_full q).isRes (ord_full q (embed_D (Fin.castAdd (k + r) i, α) q)) = true).card)
          cand_sel
          (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (embed_D (Fin.castAdd (k + r) i, α) (levelOf l j))))
          hg₀ (Real.exp_pos _).le p d mkTest
        rw [hsp]
        congr 1
        · exact hsum_old_agree _ (symRest α) p mkTest (hX_sym_early i α)
        · have hsel := hX_sym_sel i α
          dsimp only at hsel ⊢
          by_cases hik : i.val < k
          · have hsel_val : (𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
                (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                  (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩)))) = ⟨i.val + 1, by omega⟩ := by
              rw [hsel, dite_eq_left hik]
            have hpos : 0 < ((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
                (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                  (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).val := by
              rw [hsel_val]; exact Nat.succ_pos i.val
            rw [dite_eq_left hpos, dite_eq_left hik]
            have hidx : (⟨((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
                (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                  (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).val - 1,
                by have := ((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
                  (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                    (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).isLt; omega⟩ : Fin k) = ⟨i.val, hik⟩ := by
              apply Fin.ext; simp [hsel_val]
            simp only [hidx]
            exact sum_filter_actSlots slots ⟨i.val, hik⟩ p fun s =>
              mkTest ⟨(runAut s.g).toRingHom,
                enlargeBand ε (Real.exp_pos _).le ((s.band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)⟩
          · have hsel0 : (𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
                (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                  (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩)))) = 0 := by
              rw [hsel, dite_eq_right hik]
            have hnotpos : ¬ 0 < ((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
                (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                  (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).val := by
              rw [hsel0]; simp
            rw [dite_eq_right hnotpos, dite_eq_right hik]
      simp_rw [hpd, Finset.sum_add_distrib]
      congr 1
      by_cases hik : i.val < k
      · simp [hik]
      · simp [hik]
    simp_rw [hcell, Finset.sum_add_distrib]
    congr 1
    dsimp only [T_curr_marks_X]
    rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin r))) (fun j _ =>
      Finset.sum_eq_zero fun _ _ => dite_eq_right (by simp)), add_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
    have hi : (finSumFinEquiv (.inl i) : Fin (k + r)).val < k := by simp [i.isLt]
    rw [dite_eq_left hi]
    rfl
  have hbefore_Z_eq : (TwoBand.Calibration.Period.before arr_Z.R ((l : ℝ) ^ 300)).pull Env.local_fst = T_marks_Z := by
    unfold TwoBand.Calibration.Period.before
    rw [map_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => ?_
    let mkTest (mk : Marker K) : Test K A_Z :=
      Test.win (Win.marker (pr.ta.leafSec p)
        (fun w => mk.g (z_leaf i α p d w))
        (fun _ _ h => congrArg mk.g (hz_leaf_typed i α p d h))) mk.D ((l : ℝ) ^ 300)
    have horig : ((arr_Z.R ((i, α), (p, d))).original ((l : ℝ) ^ 300)).pull Env.local_fst =
        ∑ z : Fin ((pkt_Z (i, α)).R (p, d)).n, mkTest (((pkt_Z (i, α)).R (p, d)).old z) := by
      unfold TwoBand.Calibration.Period.Row.original TwoBand.Calibration.Period.stack
      rw [map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold TwoBand.Calibration.Period.test mkTest
      have hmk : ∀ (I₁ : Sector) (_ : I₁ = pr.ta.leafSec p) (f : arr_Z.X × rb_Z.U → 𝓞 K)
          (hf₁ : A_Z.Typed I₁ f) (hf₂ : A_Z.Typed (pr.ta.leafSec p) f) (D : Band),
          Test.win (Win.marker I₁ f hf₁) D ((l : ℝ) ^ 300) =
          Test.win (Win.marker (pr.ta.leafSec p) f hf₂) D ((l : ℝ) ^ 300) := by
        rintro _ rfl _ _ _ _; rfl
      exact hmk ((pkt_Z (i, α)).R (p, d)).I (hsec_Z (i, α) p d) _ _ _ _
    rw [horig]
    have hsp := sum_subprogram_markers_split (actSlots slots) (actSlots_disj slots hdisj) pr.U
      pr.a pr.ta
      (l ^ 100 - l ^ 2 * (Finset.univ.filter fun q : Fin l =>
        (𝒜_full q).isRes (ord_full q (embed_D (Fin.natAdd (k + r) i, α) q)) = true).card)
      cand_sel
      (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (embed_D (Fin.natAdd (k + r) i, α) (levelOf l j))))
      hg₀ (Real.exp_pos _).le p d mkTest
    have hnotpos : ¬ 0 < ((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
        (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
          (embed_D (Fin.natAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).val := by
      rw [hZ_sym_sel i α]; simp
    rw [hsp, dite_eq_right hnotpos, add_zero]
    exact hsum_old_agree _ (symRest α) p mkTest (hZ_sym_early i α)
  -- Exact capacities `cap_old_marks` and `cap_curr_marks` matching `Period.budget`!
  let cap_old_marks : ℝ :=
    ∑ _i : Fin (k + r), ∑ α : Rest, ∑ p : LeafPath tree, ∑ _d : Fin pr.a.q,
      (pr.ta.leafSec p).mass * (l : ℝ) ^ 300 * ∑ o : OldIdx α p, (enlargeBand ε (Real.exp_pos _).le (old_D_nom α p o)).len
  let cap_curr_marks : ℝ :=
    ∑ i : Fin k, ∑ _α : Rest, ∑ p : LeafPath tree, ∑ _d : Fin pr.a.q,
      (pr.ta.leafSec p).mass * (l : ℝ) ^ 300 *
        ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked i p = true),
          (enlargeBand ε (Real.exp_pos _).le (((slots u).band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)).len
  have hbudget_X : TwoBand.Calibration.Period.budget arr_X.R ((l : ℝ) ^ 300) = cap_old_marks + cap_curr_marks := by
    rw [budget_piMarkerState, Fintype.sum_prod_type]
    have hcell (i : Fin (k + r)) (α : Rest) :
        TwoBand.Calibration.Period.budget (pkt_X (i, α)).R ((l : ℝ) ^ 300) =
        (∑ p : LeafPath tree, ∑ _d : Fin pr.a.q,
          (pr.ta.leafSec p).mass * (l : ℝ) ^ 300 *
            ∑ o : OldIdx α p, (enlargeBand ε (Real.exp_pos _).le (old_D_nom α p o)).len) +
        if h : i.val < k then
          ∑ p : LeafPath tree, ∑ _d : Fin pr.a.q,
            (pr.ta.leafSec p).mass * (l : ℝ) ^ 300 *
              ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked ⟨i.val, h⟩ p = true),
                (enlargeBand ε (Real.exp_pos _).le (((slots u).band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)).len
        else 0 := by
      unfold TwoBand.Calibration.Period.budget
      rw [Fintype.sum_prod_type]
      have hpd (p : LeafPath tree) (d : Fin pr.a.q) :
          ((((pkt_X (i, α)).R (p, d)).I).mass * (l : ℝ) ^ 300 *
            ∑ z : Fin ((pkt_X (i, α)).R (p, d)).n, (((pkt_X (i, α)).R (p, d)).old z).D.len) =
          (pr.ta.leafSec p).mass * (l : ℝ) ^ 300 *
            ∑ o : OldIdx α p, (enlargeBand ε (Real.exp_pos _).le (old_D_nom α p o)).len +
          if h : i.val < k then
            (pr.ta.leafSec p).mass * (l : ℝ) ^ 300 *
              ∑ u ∈ Finset.univ.filter (fun u : ι_s => (slots u).marked ⟨i.val, h⟩ p = true),
                (enlargeBand ε (Real.exp_pos _).le (((slots u).band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)).len
          else 0 := by
        rw [hsec_X (i, α) p d]
        have hsp := sum_subprogram_markers_split (actSlots slots) (actSlots_disj slots hdisj) pr.U
          pr.a pr.ta
          (l ^ 100 - l ^ 2 * (Finset.univ.filter fun q : Fin l =>
            (𝒜_full q).isRes (ord_full q (embed_D (Fin.castAdd (k + r) i, α) q)) = true).card)
          cand_sel
          (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (embed_D (Fin.castAdd (k + r) i, α) (levelOf l j))))
          hg₀ (Real.exp_pos _).le p d (fun mk => mk.D.len)
        rw [hsp, hsum_old_agree _ (symRest α) p (fun mk => mk.D.len) (hX_sym_early i α)]
        have hsel := hX_sym_sel i α
        dsimp only at hsel ⊢
        by_cases hik : i.val < k
        · have hsel_val : (𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
              (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩)))) = ⟨i.val + 1, by omega⟩ := by
            rw [hsel, dite_eq_left hik]
          have hpos : 0 < ((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
              (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).val := by
            rw [hsel_val]; exact Nat.succ_pos i.val
          rw [dite_eq_left hpos, dite_eq_left hik, mul_add]
          congr 2
          have hidx : (⟨((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
              (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).val - 1,
              by have := ((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
                (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                  (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).isLt; omega⟩ : Fin k) = ⟨i.val, hik⟩ := by
            apply Fin.ext; simp [hsel_val]
          simp only [hidx]
          exact sum_filter_actSlots slots ⟨i.val, hik⟩ p fun s =>
            (enlargeBand ε (Real.exp_pos _).le ((s.band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)).len
        · have hsel0 : (𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
              (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩)))) = 0 := by
            rw [hsel, dite_eq_right hik]
          have hnotpos : ¬ 0 < ((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
              (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                (embed_D (Fin.castAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).val := by
            rw [hsel0]; simp
          rw [dite_eq_right hnotpos, dite_eq_right hik, add_zero, add_zero]
      simp_rw [hpd, Finset.sum_add_distrib]
      congr 1
      by_cases hik : i.val < k
      · simp only [dite_eq_left hik]
      · simp only [dite_eq_right hik, Finset.sum_const_zero]
    simp_rw [hcell, Finset.sum_add_distrib]
    congr 1
    dsimp only [cap_curr_marks]
    rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin r))) (fun j _ =>
      Finset.sum_eq_zero fun _ _ => dite_eq_right (by simp)), add_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
    have hi : (finSumFinEquiv (.inl i) : Fin (k + r)).val < k := by simp [i.isLt]
    rw [dite_eq_left hi]
    rfl
  have hbudget_Z : TwoBand.Calibration.Period.budget arr_Z.R ((l : ℝ) ^ 300) = cap_old_marks := by
    rw [budget_piMarkerState, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
    unfold TwoBand.Calibration.Period.budget
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hsec_Z (i, α) p d]
    congr 1
    have hsp := sum_subprogram_markers_split (actSlots slots) (actSlots_disj slots hdisj) pr.U
      pr.a pr.ta
      (l ^ 100 - l ^ 2 * (Finset.univ.filter fun q : Fin l =>
        (𝒜_full q).isRes (ord_full q (embed_D (Fin.natAdd (k + r) i, α) q)) = true).card)
      cand_sel
      (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (embed_D (Fin.natAdd (k + r) i, α) (levelOf l j))))
      hg₀ (Real.exp_pos _).le p d (fun mk => mk.D.len)
    have hnotpos : ¬ 0 < ((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
        (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
          (embed_D (Fin.natAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).val := by
      rw [hZ_sym_sel i α]; simp
    rw [hsp, dite_eq_right hnotpos, add_zero]
    exact hsum_old_agree _ (symRest α) p (fun mk => mk.D.len) (hZ_sym_early i α)
  -- Prefix/basal/base `Test`s
  let T_pref_X (j : ℕ) : Test K A_X :=
    ∑ i : Fin (k + r), ∑ α : Rest, ∑ d : Fin pr.a.q,
      Test.tap ⟨Cut.full I₀, x_prime i α d, hx_prime_typed i α d, P_mod j⟩ ((l : ℝ) ^ 200)
  let T_basal_X : Test K A_X :=
    ∑ i : Fin (k + r), ∑ α : Rest, ∑ d : Fin pr.a.q,
      Test.tap ⟨Cut.full I₀, x_prime i α d, hx_prime_typed i α d, 0⟩ (d_α α)
  let T_base_X (j : ℕ) : Test K A_X := (T_old_marks_X + T_curr_marks_X) + T_pref_X j + T_basal_X
  let T_pref_Z (j : ℕ) : Test K A_Z :=
    ∑ i : Fin (k + r), ∑ α : Rest, ∑ d : Fin pr.a.q,
      Test.tap ⟨Cut.full I₀, z_prime i α d, hz_prime_typed i α d, P_mod j⟩ ((l : ℝ) ^ 200)
  let T_basal_Z : Test K A_Z :=
    ∑ i : Fin (k + r), ∑ α : Rest, ∑ d : Fin pr.a.q,
      Test.tap ⟨Cut.full I₀, z_prime i α d, hz_prime_typed i α d, 0⟩ (d_α α)
  let T_base_Z (j : ℕ) : Test K A_Z := T_marks_Z + T_pref_Z j + T_basal_Z
  -- Shared old-marker thermal bound `therm_bd`
  let C_old_raw : ℝ := 1 + ∑ p : LeafPath tree, ∑ j_e : Fin pr.e,
    ((1 + ∑ s ∈ Finset.range (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s).card) +
      k * pr.e + ∑ s : Fin (k + 1), (patternOfSlots pr.σ (actSlots slots) (p, j_e) s.val).card : ℝ)
  let N_old_bd : ℝ := (l : ℝ) * C_old_raw
  let M_old_ratio : ℝ := Real.exp (-(l : ℝ) + ε)
  let therm_bd : ℝ := M_old_ratio *
    (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * N_old_bd *
      TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105) * (Module.finrank ℚ K : ℝ))
  have hfee_old_common :
      κ₀ * T_old_marks_X.fee / denom ≤ therm_bd ∧ κ₀ * T_marks_Z.fee / denom ≤ therm_bd := by
    let ι_old := Σ i : Fin (k + r), Σ α : Rest, Σ p : LeafPath tree, Σ _d : Fin pr.a.q, OldIdx α p
    have hM_old_pos : 0 < κ₀ * Real.exp ((l : ℝ) - ε) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hlo_old (α : Rest) (p : LeafPath tree) (o : OldIdx α p) :
        κ₀ * Real.exp ((l : ℝ) - ε) ≤ (enlargeBand ε (Real.exp_pos _).le (old_D_nom α p o)).lo := by
      have h1 := (hold_props.2.1 (symRest α) p o).1
      change κ₀ * Real.exp ((l : ℝ) - ε) ≤ Real.exp (-ε) * (old_D_nom α p o).lo
      calc κ₀ * Real.exp ((l : ℝ) - ε) = Real.exp (-ε) * (κ₀ * Real.exp (l : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ Real.exp (-ε) * (old_D_nom α p o).lo := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have hlen_old (α : Rest) (p : LeafPath tree) (o : OldIdx α p) :
        pr.d_min ≤ (enlargeBand ε (Real.exp_pos _).le (old_D_nom α p o)).len := by
      rw [enlargeBand_len]
      linarith only [hold_dmin α p o, Real.exp_pos (-((Real.log (l : ℝ)) ^ 2))]
    have hmass_sum :
        (∑ x : ι_old, (pr.ta.leafSec x.2.2.1).mass) ≤
          ((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * N_old_bd * denom := by
      have h1 : (∑ x : ι_old, (pr.ta.leafSec x.2.2.1).mass) =
          ∑ _i : Fin (k + r), ∑ α : Rest, ∑ p : LeafPath tree, ∑ _d : Fin pr.a.q,
            (Fintype.card (OldIdx α p) : ℝ) * I₀.mass := by
        dsimp only [ι_old]
        simp_rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          (pr.ta.leafSec_mass p).trans pr.ta.sec_mass.symm]
      rw [h1]
      calc ∑ _i : Fin (k + r), ∑ α : Rest, ∑ p : LeafPath tree, ∑ _d : Fin pr.a.q,
              (Fintype.card (OldIdx α p) : ℝ) * I₀.mass
          ≤ ∑ _i : Fin (k + r), ∑ _α : Rest, ∑ _p : LeafPath tree, ∑ _d : Fin pr.a.q,
              N_old_bd * I₀.mass :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun p _ =>
              Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (hOldIdx_card_le α p) I₀.mass_pos.le
        _ = ((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * N_old_bd * denom := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, LeafPath.card_eq_numLeaves,
              nsmul_eq_mul, denom]
            ring
    have hratio : κ₀ * (1 / (κ₀ * Real.exp ((l : ℝ) - ε))) = M_old_ratio := by
      dsimp only [M_old_ratio]
      rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul, ← Real.exp_neg]
      congr 1; ring
    have he1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hms_nn : 0 ≤ TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105) :=
      TwoBand.Calibration.Period.markerSize_nonneg pr.hd_min_pos (by positivity)
    have hNold_nn : 0 ≤ N_old_bd :=
      mul_nonneg hG_pos.le (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg zero_le_one
          (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (Nat.cast_nonneg _)))
    have hX_fee : κ₀ * T_old_marks_X.fee / denom ≤ therm_bd := by
      have hT_eq : T_old_marks_X = ∑ x : ι_old,
          Test.win (Win.marker (pr.ta.leafSec x.2.2.1)
            (fun w => (runAut (old_g x.2.1 x.2.2.1 x.2.2.2.2)) (x_leaf x.1 x.2.1 x.2.2.1 x.2.2.2.1 w))
            (fun _ _ h => congrArg _ (hx_leaf_typed x.1 x.2.1 x.2.2.1 x.2.2.2.1 h)))
            (enlargeBand ε (Real.exp_pos _).le (old_D_nom x.2.1 x.2.2.1 x.2.2.2.2)) ((l : ℝ) ^ 300) := by
        dsimp only [T_old_marks_X, ι_old]; simp_rw [Fintype.sum_sigma]
      have hfee := sum_old_markers_fee_le
        (fun x : ι_old => pr.ta.leafSec x.2.2.1)
        (fun x : ι_old => fun w => (runAut (old_g x.2.1 x.2.2.1 x.2.2.2.2)) (x_leaf x.1 x.2.1 x.2.2.1 x.2.2.2.1 w))
        (fun x : ι_old => fun _ _ h => congrArg _ (hx_leaf_typed x.1 x.2.1 x.2.2.1 x.2.2.2.1 h))
        (fun x : ι_old => enlargeBand ε (Real.exp_pos _).le (old_D_nom x.2.1 x.2.2.1 x.2.2.2.2))
        ((l : ℝ) ^ 300) (H_sig := (l : ℝ) ^ 105) hM_old_pos pr.hd_min_pos (by positivity)
        (fun x => hlo_old x.2.1 x.2.2.1 x.2.2.2.2) (fun x => hlen_old x.2.1 x.2.2.1 x.2.2.2.2)
        (fun x ρ w => by
          have hnorm : ‖ρ ((runAut (old_g x.2.1 x.2.2.1 x.2.2.2.2)) (x_leaf x.1 x.2.1 x.2.2.1 x.2.2.2.1 w) : K)‖ ≤
              Real.exp ((l : ℝ) ^ 105) := by
            let ρ' : K →+* ℂ := ρ.comp (old_g x.2.1 x.2.2.1 x.2.2.2.2).toRingHom
            exact hx_leaf_norm x.1 x.2.1 x.2.2.1 x.2.2.2.1 w ρ'
          exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
            (max_le (Real.one_le_exp (by positivity)) hnorm)).trans_eq (Real.log_exp _))
      rw [← hT_eq] at hfee
      have hstep : κ₀ * T_old_marks_X.fee / denom ≤
          M_old_ratio * (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * N_old_bd *
            TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105)) := by
        rw [div_le_iff₀ hdenom_pos]
        calc κ₀ * T_old_marks_X.fee
            ≤ κ₀ * (1 / (κ₀ * Real.exp ((l : ℝ) - ε)) * (∑ x : ι_old, (pr.ta.leafSec x.2.2.1).mass) *
                TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105)) :=
              mul_le_mul_of_nonneg_left hfee (Real.exp_pos _).le
          _ = M_old_ratio * (∑ x : ι_old, (pr.ta.leafSec x.2.2.1).mass) *
                TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105) := by
              rw [← mul_assoc, ← mul_assoc, hratio]
          _ ≤ M_old_ratio * (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * N_old_bd * denom) *
                TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass_sum (Real.exp_pos _).le) hms_nn
          _ = M_old_ratio * (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * N_old_bd *
                TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105)) * denom := by ring
      exact (hstep.trans (le_mul_of_one_le_right
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)) hNold_nn) hms_nn)) he1)).trans_eq (by dsimp only [therm_bd]; ring)
    have hZ_fee : κ₀ * T_marks_Z.fee / denom ≤ therm_bd := by
      have hT_eq : T_marks_Z = ∑ x : ι_old,
          Test.win (Win.marker (pr.ta.leafSec x.2.2.1)
            (fun w => (runAut (old_g x.2.1 x.2.2.1 x.2.2.2.2)) (z_leaf x.1 x.2.1 x.2.2.1 x.2.2.2.1 w))
            (fun _ _ h => congrArg _ (hz_leaf_typed x.1 x.2.1 x.2.2.1 x.2.2.2.1 h)))
            (enlargeBand ε (Real.exp_pos _).le (old_D_nom x.2.1 x.2.2.1 x.2.2.2.2)) ((l : ℝ) ^ 300) := by
        dsimp only [T_marks_Z, ι_old]; simp_rw [Fintype.sum_sigma]
      have hfee := sum_old_markers_fee_le
        (fun x : ι_old => pr.ta.leafSec x.2.2.1)
        (fun x : ι_old => fun w => (runAut (old_g x.2.1 x.2.2.1 x.2.2.2.2)) (z_leaf x.1 x.2.1 x.2.2.1 x.2.2.2.1 w))
        (fun x : ι_old => fun _ _ h => congrArg _ (hz_leaf_typed x.1 x.2.1 x.2.2.1 x.2.2.2.1 h))
        (fun x : ι_old => enlargeBand ε (Real.exp_pos _).le (old_D_nom x.2.1 x.2.2.1 x.2.2.2.2))
        ((l : ℝ) ^ 300) (H_sig := (l : ℝ) ^ 105) hM_old_pos pr.hd_min_pos (by positivity)
        (fun x => hlo_old x.2.1 x.2.2.1 x.2.2.2.2) (fun x => hlen_old x.2.1 x.2.2.1 x.2.2.2.2)
        (fun x ρ w => by
          have hnorm : ‖ρ ((runAut (old_g x.2.1 x.2.2.1 x.2.2.2.2)) (z_leaf x.1 x.2.1 x.2.2.1 x.2.2.2.1 w) : K)‖ ≤
              Real.exp ((l : ℝ) ^ 105) := by
            let ρ' : K →+* ℂ := ρ.comp (old_g x.2.1 x.2.2.1 x.2.2.2.2).toRingHom
            exact hz_leaf_norm x.1 x.2.1 x.2.2.1 x.2.2.2.1 w ρ'
          exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
            (max_le (Real.one_le_exp (by positivity)) hnorm)).trans_eq (Real.log_exp _))
      rw [← hT_eq] at hfee
      have hstep : κ₀ * T_marks_Z.fee / denom ≤
          M_old_ratio * (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * N_old_bd *
            TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105)) := by
        rw [div_le_iff₀ hdenom_pos]
        calc κ₀ * T_marks_Z.fee
            ≤ κ₀ * (1 / (κ₀ * Real.exp ((l : ℝ) - ε)) * (∑ x : ι_old, (pr.ta.leafSec x.2.2.1).mass) *
                TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105)) :=
              mul_le_mul_of_nonneg_left hfee (Real.exp_pos _).le
          _ = M_old_ratio * (∑ x : ι_old, (pr.ta.leafSec x.2.2.1).mass) *
                TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105) := by
              rw [← mul_assoc, ← mul_assoc, hratio]
          _ ≤ M_old_ratio * (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * N_old_bd * denom) *
                TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass_sum (Real.exp_pos _).le) hms_nn
          _ = M_old_ratio * (((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * N_old_bd *
                TwoBand.Calibration.Period.markerSize pr.d_min ((l : ℝ) ^ 105)) * denom := by ring
      exact (hstep.trans (le_mul_of_one_le_right
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)) hNold_nn) hms_nn)) he1)).trans_eq (by dsimp only [therm_bd]; ring)
    exact ⟨hX_fee, hZ_fee⟩
  -- Shared `env_X_read_identities` & `env_D_split_XZ_diffs`
  have hX_id := env_X_read_identities pkt_X (fun _ => pr.a.S.M) run_X M_rest hdet_rest ((l : ℝ) ^ 300)
  have hZ_id := env_X_read_identities pkt_Z (fun _ => pr.a.S.M) run_Z M_rest hdet_rest ((l : ℝ) ^ 300)
  have hD_diff := env_D_split_XZ_diffs pkt_D (fun _ => pr.a.S.M) run_D M_rest hdet_rest P ((l : ℝ) ^ 300)
  -- Helper: `Word_Z_pi` (for `prior_sat_Z` and `reserve_prefix_ext`) and `Word_X_pi` (for `prior_sat_X`)!
  let n_X := updateSize n_const p_sel (k + r)
  let 𝒜_X := updateAlph 𝒜_const p_sel (thmCAlphabetX k r)
  let ord_X := updateOrd 𝒜_const n_const ord_const p_sel (thmCAlphabetX k r) (Equiv.refl _)
  let Word_X := ∀ p : Fin l, Fin (n_X p)
  let e_X_pi : Word_X ≃ Fin (k + r) × Rest :=
    { toFun := fun ν => (polSelOf n_const p_sel ν, polRestOf n_const p_sel ν)
      invFun := fun w => insWord n_const p_sel w.1 w.2
      left_inv := fun ν => funext fun p => by
        dsimp only [insWord, polSelOf, polRestOf]
        by_cases hp : p = p_sel
        · subst hp; simp
        · simp [hp]
      right_inv := fun ⟨a, α⟩ => Prod.ext (by simp [insWord, polSelOf])
        (funext fun ⟨p, hp⟩ => by simp [insWord, polRestOf, hp]) }
  let n_Z := updateSize n_const p_sel (k + r)
  let 𝒜_Z := updateAlph 𝒜_const p_sel (thmCAlphabetZ k r)
  let ord_Z := updateOrd 𝒜_const n_const ord_const p_sel (thmCAlphabetZ k r) (Equiv.refl _)
  let Word_Z := ∀ p : Fin l, Fin (n_Z p)
  let e_Z_pi : Word_Z ≃ Fin (k + r) × Rest := e_X_pi
  let M_XZ_fac (p : Fin l) : Matrix (Fin (n_X p)) (Fin (n_X p)) (𝓞 K) :=
    if hp : p = p_sel then
      Matrix.reindex (finCongr (by rw [hp]; simp [n_X, updateSize])).symm
        (finCongr (by rw [hp]; simp [n_X, updateSize])).symm (1 : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 K))
    else
      Matrix.reindex (finCongr (by dsimp only [n_X, updateSize]; rw [Function.update_of_ne hp])).symm
        (finCongr (by dsimp only [n_X, updateSize]; rw [Function.update_of_ne hp])).symm (x_sel.M_fac p)
  have hM_fac_XZ_det : ∀ p : Fin l, IsUnit (M_XZ_fac p).det := by
    intro p; dsimp only [M_XZ_fac]; by_cases hp : p = p_sel
    · subst hp; simp
    · simp only [hp, ↓reduceDIte]; simpa only [Matrix.det_reindex_self] using hx_det p
  have hM_fac_XZ_bd : ∀ p i a (ρ : K →+* ℂ),
      ‖ρ ((M_XZ_fac p i a : 𝓞 K) : K)‖ ≤ thmCBH pr := by
    intro p i a ρ; dsimp only [M_XZ_fac]; by_cases hp : p = p_sel
    · subst hp; simp only [↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      split_ifs
      · simp only [map_one, norm_one]; exact hBH1
      · simp only [map_zero, norm_zero]; exact zero_le_one.trans hBH1
    · simp only [hp, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply]; exact hx_bd p _ _ ρ
  -- Agreement of `pkt_X_pi ν` with `pkt_X (e_X_pi ν)` and `pkt_Z_pi ν` with `pkt_Z (e_Z_pi ν)`!
  have hpkt_X_pi (ν : Word_X) :
      (fun j : Fin l => (𝒜_X (levelOf l j)).sym (ord_X (levelOf l j) (ν (levelOf l j)))) =
      (fun j : Fin l => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j)
        (embed_D (Fin.castAdd (k + r) (e_X_pi ν).1, (e_X_pi ν).2) (levelOf l j)))) ∧
      (Finset.univ.filter fun p : Fin l => (𝒜_X p).isRes (ord_X p (ν p)) = true).card =
      (Finset.univ.filter fun p : Fin l => (𝒜_full p).isRes (ord_full p
        (embed_D (Fin.castAdd (k + r) (e_X_pi ν).1, (e_X_pi ν).2) p)) = true).card := by
    constructor
    · funext j; generalize levelOf l j = p
      by_cases hp : p = p_sel
      · subst hp
        dsimp only [𝒜_X, ord_X, 𝒜_full, ord_full]
        rw [updateAlph_sym_self 𝒜_const n_const ord_const p_sel (thmCAlphabetX k r) (Equiv.refl _),
          updateAlph_sym_self 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)]
        change (thmCAlphabetX k r).sym (e_X_pi ν).1 =
          (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).sym ((finCongr hupd_sel) (embed_D (Fin.castAdd (k + r) (e_X_pi ν).1, (e_X_pi ν).2) p_sel))
        rw [hembed_sel]; dsimp only [fullSelAlphabet]; rw [finSumFinEquiv.symm_apply_apply]
        change (if h : (e_X_pi ν).1.val < k then (⟨(e_X_pi ν).1.val + 1, by omega⟩ : Fin (k + 1)) else 0) =
          (if h : (Fin.castAdd (k + r) (e_X_pi ν).1).val < k then (⟨(Fin.castAdd (k + r) (e_X_pi ν).1).val + 1, by omega⟩ : Fin (k + 1)) else 0)
        simp only [Fin.val_castAdd]
      · rw [updateAlph_sym_ne 𝒜_const n_const ord_const p_sel (thmCAlphabetX k r) (Equiv.refl _) hp,
          updateAlph_sym_ne 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp]
        congr 2; apply Fin.ext; simp [e_X_pi, embed_D, insWord, polRestOf, hp, finCongr, Fin.val_cast]
    · refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
      by_cases hp : p = p_sel
      · subst hp
        dsimp only [𝒜_X, ord_X, 𝒜_full, ord_full]
        rw [updateAlph_isRes_self 𝒜_const n_const ord_const p_sel (thmCAlphabetX k r) (Equiv.refl _),
          updateAlph_isRes_self 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)]
        change ((thmCAlphabetX k r).isRes (e_X_pi ν).1 = true) ↔
          ((fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).isRes ((finCongr hupd_sel) (embed_D (Fin.castAdd (k + r) (e_X_pi ν).1, (e_X_pi ν).2) p_sel)) = true)
        rw [hembed_sel]; dsimp only [fullSelAlphabet]; rw [finSumFinEquiv.symm_apply_apply]
        change (false = true) ↔ (decide (k + r ≤ (Fin.castAdd (k + r) (e_X_pi ν).1).val) = true)
        rw [Bool.false_eq_true, decide_eq_true_eq, Fin.val_castAdd, false_iff, not_le]
        exact (e_X_pi ν).1.isLt
      · rw [updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel (thmCAlphabetX k r) (Equiv.refl _) hp,
          updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp]
        refine iff_of_eq (congrArg (fun x => (𝒜_const p).isRes (ord_const p x) = true) (Fin.ext ?_))
        simp [e_X_pi, embed_D, insWord, polRestOf, hp, finCongr, Fin.val_cast]
  have hpkt_Z_pi (ν : Word_Z) :
      (fun j : Fin l => (𝒜_Z (levelOf l j)).sym (ord_Z (levelOf l j) (ν (levelOf l j)))) =
      (fun j : Fin l => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j)
        (embed_D (Fin.natAdd (k + r) (e_Z_pi ν).1, (e_Z_pi ν).2) (levelOf l j)))) ∧
      (Finset.univ.filter fun p : Fin l => (𝒜_Z p).isRes (ord_Z p (ν p)) = true).card =
      (Finset.univ.filter fun p : Fin l => (𝒜_full p).isRes (ord_full p
        (embed_D (Fin.natAdd (k + r) (e_Z_pi ν).1, (e_Z_pi ν).2) p)) = true).card := by
    constructor
    · funext j; generalize levelOf l j = p
      by_cases hp : p = p_sel
      · subst hp
        dsimp only [𝒜_Z, ord_Z, 𝒜_full, ord_full]
        rw [updateAlph_sym_self 𝒜_const n_const ord_const p_sel (thmCAlphabetZ k r) (Equiv.refl _),
          updateAlph_sym_self 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)]
        change (0 : Fin (k + 1)) =
          (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).sym ((finCongr hupd_sel) (embed_D (Fin.natAdd (k + r) (e_Z_pi ν).1, (e_Z_pi ν).2) p_sel))
        rw [hembed_sel]; dsimp only [fullSelAlphabet]; rw [finSumFinEquiv.symm_apply_apply]
        change (0 : Fin (k + 1)) =
          (if h : (Fin.natAdd (k + r) (e_Z_pi ν).1).val < k then (⟨(Fin.natAdd (k + r) (e_Z_pi ν).1).val + 1, by omega⟩ : Fin (k + 1)) else 0)
        symm; exact dite_eq_right (by simp only [Fin.val_natAdd]; omega)
      · rw [updateAlph_sym_ne 𝒜_const n_const ord_const p_sel (thmCAlphabetZ k r) (Equiv.refl _) hp,
          updateAlph_sym_ne 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp]
        congr 2; apply Fin.ext; simp [e_Z_pi, e_X_pi, embed_D, insWord, polRestOf, hp, finCongr, Fin.val_cast]
    · refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
      by_cases hp : p = p_sel
      · subst hp
        dsimp only [𝒜_Z, ord_Z, 𝒜_full, ord_full]
        rw [updateAlph_isRes_self 𝒜_const n_const ord_const p_sel (thmCAlphabetZ k r) (Equiv.refl _),
          updateAlph_isRes_self 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _)]
        change (true = true) ↔
          ((fullSelAlphabet 𝒜_D (Equiv.refl _) k_x).isRes ((finCongr hupd_sel) (embed_D (Fin.natAdd (k + r) (e_Z_pi ν).1, (e_Z_pi ν).2) p_sel)) = true)
        rw [hembed_sel]; dsimp only [fullSelAlphabet]; rw [finSumFinEquiv.symm_apply_apply]
        change (true = true) ↔ (decide (k + r ≤ (Fin.natAdd (k + r) (e_Z_pi ν).1).val) = true)
        rw [decide_eq_true_eq, Fin.val_natAdd]
        exact ⟨fun _ => Nat.le_add_right _ _, fun _ => rfl⟩
      · rw [updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel (thmCAlphabetZ k r) (Equiv.refl _) hp,
          updateAlph_isRes_ne 𝒜_const n_const ord_const p_sel (fullSelAlphabet 𝒜_D (Equiv.refl _) k_x) (Equiv.refl _) hp]
        refine iff_of_eq (congrArg (fun x => (𝒜_const p).isRes (ord_const p x) = true) (Fin.ext ?_))
        simp [e_Z_pi, e_X_pi, embed_D, insWord, polRestOf, hp, finCongr, Fin.val_cast]
  -- Thermal agreement on `Z` (used both for `reserve_thermal` and `reserve_prefix_ext`)!
  have hmem_Z (i : Fin (k + r)) (α : Rest) (p : LeafPath tree) (d : Fin pr.a.q)
      (z : Fin ((pkt_Z (i, α)).R (p, d)).n) :
      ∃ o : OldIdx α p, (((pkt_Z (i, α)).R (p, d)).old z).D =
        enlargeBand ε (Real.exp_pos _).le (old_D_nom α p o) := by
    let P_pred (mk : Marker K) : ℕ :=
      if mk.D = (((pkt_Z (i, α)).R (p, d)).old z).D then 1 else 0
    have hpos : 0 < ∑ z' : Fin ((pkt_Z (i, α)).R (p, d)).n, P_pred (((pkt_Z (i, α)).R (p, d)).old z') :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨z, Finset.mem_univ _, by simp [P_pred]⟩
    have hsp := sum_subprogram_markers_split (actSlots slots) (actSlots_disj slots hdisj) pr.U
      pr.a pr.ta
      (l ^ 100 - l ^ 2 * (Finset.univ.filter fun q : Fin l =>
        (𝒜_full q).isRes (ord_full q (embed_D (Fin.natAdd (k + r) i, α) q)) = true).card)
      cand_sel
      (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (embed_D (Fin.natAdd (k + r) i, α) (levelOf l j))))
      hg₀ (Real.exp_pos _).le p d P_pred
    have hnotpos : ¬ 0 < ((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
        (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
          (embed_D (Fin.natAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).val := by
      rw [hZ_sym_sel i α]; simp
    rw [hsp, dite_eq_right hnotpos, add_zero,
      hsum_old_agree _ (symRest α) p P_pred (hZ_sym_early i α)] at hpos
    obtain ⟨o, _, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    dsimp only [P_pred] at ho
    split_ifs at ho with heq
    · exact ⟨o, heq.symm⟩
    · exact absurd rfl ho
  have htherm_Z (v : FinPlace K) (j : ℕ) :
      |(TwoBand.Calibration.Period.background rb_Z.C 1).net P.C (T_base_Z j) -
        (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z j)| / denom ≤ therm_bd := by
    have hPL_ne : NeZero (P_mod j) := ⟨(pow_pos hD_prod_pos _).ne'⟩
    let M_1 : Matrix (Fin (k + r) × Rest) (Fin (k + r) × Rest) (𝓞 K) :=
      Matrix.of fun w₁ w₂ => (1 : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2
    let m_Z : Test K A_Z :=
      (TwoBand.Calibration.Period.before arr_Z.R ((l : ℝ) ^ 300)).pull Env.local_fst +
        TwoBand.Calibration.Period.outputs (matOutputs M_1 (P_mod j) (fun w => d_α w.2) ((l : ℝ) ^ 200)) rb_Z.typed
    have hnetC : (TwoBand.Calibration.Period.background rb_Z.C 1).net P.C (T_base_Z j) =
        (TwoBand.Calibration.Period.background rb_Z.C 1).net P.C m_Z := by
      refine le_antisymm
        (background_net_mono (TwoBand.Calibration.Period.approx_background rb_Z.C 1) P.C_transfer fun L => by
          have h := hZ_id.2.1 L (P_L := P_mod j) ((l : ℝ) ^ 200) d_α; dsimp only [T_base_Z, m_Z]; rw [← hbefore_Z_eq]; exact le_of_eq h)
        (background_net_mono (TwoBand.Calibration.Period.approx_background rb_Z.C 1) P.C_transfer fun L => by
          have h := hZ_id.2.1 L (P_L := P_mod j) ((l : ℝ) ^ 200) d_α; dsimp only [T_base_Z, m_Z]; rw [← hbefore_Z_eq]; exact le_of_eq h.symm)
    have hnetW : (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z j) =
        (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) m_Z := by
      refine le_antisymm
        (background_net_mono (TwoBand.Calibration.Period.approx_background rb_Z.C 1) (P.W_transfer v (Real.exp_pos _)) fun L => by
          have h := hZ_id.2.1 L (P_L := P_mod j) ((l : ℝ) ^ 200) d_α; dsimp only [T_base_Z, m_Z]; rw [← hbefore_Z_eq]; exact le_of_eq h)
        (background_net_mono (TwoBand.Calibration.Period.approx_background rb_Z.C 1) (P.W_transfer v (Real.exp_pos _)) fun L => by
          have h := hZ_id.2.1 L (P_L := P_mod j) ((l : ℝ) ^ 200) d_α; dsimp only [T_base_Z, m_Z]; rw [← hbefore_Z_eq]; exact le_of_eq h.symm)
    rw [hnetC, hnetW]
    have hM_old_pos : 0 < κ₀ * Real.exp ((l : ℝ) - ε) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hNold_nn : 0 ≤ N_old_bd :=
      mul_nonneg hG_pos.le (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg zero_le_one
          (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (Nat.cast_nonneg _)))
    have hta_res := reserve_thermal_agreement (T_M := (l : ℝ) ^ 300) arr_Z.R (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) rb_Z P v
      (κ₀ := κ₀) (M_old := κ₀ * Real.exp ((l : ℝ) - ε)) (d_min := pr.d_min) (H_sig := (l : ℝ) ^ 105)
      (S_mass := ((k + r : ℕ) : ℝ) * (tree.numLeaves : ℝ) * denom) (N_old := N_old_bd)
      (Real.exp_pos _) hM_old_pos pr.hd_min_pos (by positivity) hNold_nn
      (fun y z u hu => by
        rcases y with ⟨⟨i, α⟩, ⟨p, d⟩⟩
        obtain ⟨o, ho⟩ := hmem_Z i α p d z
        change u ∈ (((pkt_Z (i, α)).R (p, d)).old z).D at hu
        rw [ho] at hu
        have h1 := (hold_props.2.1 (symRest α) p o).1
        have hlo : κ₀ * Real.exp ((l : ℝ) - ε) ≤ (enlargeBand ε (Real.exp_pos _).le (old_D_nom α p o)).lo := by
          change κ₀ * Real.exp ((l : ℝ) - ε) ≤ Real.exp (-ε) * (old_D_nom α p o).lo
          calc κ₀ * Real.exp ((l : ℝ) - ε) = Real.exp (-ε) * (κ₀ * Real.exp (l : ℝ)) := by
                rw [sub_eq_add_neg, Real.exp_add]; ring
            _ ≤ Real.exp (-ε) * (old_D_nom α p o).lo := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        exact hlo.trans hu.1)
      (by
        change (∑ y : (Fin (k + r) × Rest) × (LeafPath tree × Fin pr.a.q), ((pkt_Z y.1).R y.2).I.mass) ≤ _
        simp_rw [hsec_Z, (pr.ta.leafSec_mass _).trans pr.ta.sec_mass.symm, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, LeafPath.card_eq_numLeaves, nsmul_eq_mul, Nat.cast_mul, denom]
        exact le_of_eq (by ring))
      (fun y => by
        rcases y with ⟨⟨i, α⟩, ⟨p, d⟩⟩
        have hn_eq : ((pkt_Z (i, α)).R (p, d)).n = Fintype.card (OldIdx α p) := by
          have hsp := sum_subprogram_markers_split (actSlots slots) (actSlots_disj slots hdisj) pr.U
            pr.a pr.ta
            (l ^ 100 - l ^ 2 * (Finset.univ.filter fun q : Fin l =>
              (𝒜_full q).isRes (ord_full q (embed_D (Fin.natAdd (k + r) i, α) q)) = true).card)
            cand_sel
            (fun j => (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (embed_D (Fin.natAdd (k + r) i, α) (levelOf l j))))
            hg₀ (Real.exp_pos _).le p d (fun _ => (1 : ℕ))
          have hnotpos : ¬ 0 < ((𝒜_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))).sym
              (ord_full (levelOf l (levelOf l ⟨g₀, hg₀⟩))
                (embed_D (Fin.natAdd (k + r) i, α) (levelOf l (levelOf l ⟨g₀, hg₀⟩))))).val := by
            rw [hZ_sym_sel i α]; simp
          dsimp only at hsp
          rw [dite_eq_right hnotpos, add_zero,
            hsum_old_agree _ (symRest α) p (fun _ => (1 : ℕ)) (hZ_sym_early i α)] at hsp
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using hsp
        change (((pkt_Z (i, α)).R (p, d)).n : ℝ) ≤ N_old_bd
        rw [hn_eq]
        exact hOldIdx_card_le α p)
      (fun y z => by
        rcases y with ⟨⟨i, α⟩, ⟨p, d⟩⟩
        obtain ⟨o, ho⟩ := hmem_Z i α p d z
        change pr.d_min ≤ (((pkt_Z (i, α)).R (p, d)).old z).D.len
        rw [ho, enlargeBand_len]
        linarith only [hold_dmin α p o, Real.exp_pos (-((Real.log (l : ℝ)) ^ 2))])
      (fun y ρ x => by
        rcases y with ⟨⟨i, α⟩, ⟨p, d⟩⟩
        have hnorm : ‖ρ (((pkt_Z (i, α)).R (p, d)).z (x (i, α)) : K)‖ ≤ Real.exp ((l : ℝ) ^ 105) :=
          thmC_leaf_norm_le pr hsub_sum_le hdisj
            ((Finset.card_filter_le (Finset.univ : Finset (Fin l)) _).trans_eq (Fintype.card_fin l)) hg₀ cand_sel _ p d _ ρ
        exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
          (max_le (Real.one_le_exp (by positivity)) hnorm)).trans_eq (Real.log_exp _))
      (matOutputs M_1 (P_mod j) (fun w => d_α w.2) ((l : ℝ) ^ 200))
    rw [abs_of_nonneg hta_res.1, div_le_iff₀ hdenom_pos]
    refine hta_res.2.trans_eq ?_
    have hratio : κ₀ / (κ₀ * Real.exp ((l : ℝ) - ε)) = M_old_ratio := by
      dsimp only [M_old_ratio]
      rw [div_mul_eq_div_div, div_self (Real.exp_pos _).ne', one_div, ← Real.exp_neg]
      congr 1; ring
    rw [hratio]; dsimp only [therm_bd]; ring
  -- Assemble `CalibratedSystem`!
  refine ⟨{
    A_idx := Rest
    b_batch := pr.a.q
    hb_pos := pr.a.hq
    η := η
    hη_pos := Real.exp_pos _
    hη_small := pr.ta.η_small
    I₀ := I₀
    ta := pr.ta
    hleaf_mass_eq := fun p => (pr.ta.leafSec_mass p).trans pr.ta.sec_mass.symm
    denom := denom
    hdenom_eq := rfl
    hdenom_pos := hdenom_pos
    κ₀ := κ₀
    hκ₀_pos := Real.exp_pos _
    ε := ε
    hε_pos := Real.exp_pos _
    hε_eq := rfl
    hε_tree := pr.hε_tree
    L_star := l
    hL_star_ge := le_trans (le_max_right 4 a_max) pr.hl_ge
    hL_star_le := by
      calc (l : ℝ) = (l : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (l : ℝ) ^ 50 := pow_le_pow_right₀ (by linarith only [hG_ge4]) (by norm_num)
    P_mod := P_mod
    hP_mod_eq := fun _ => by dsimp only [P_mod]; rw [pr.hD_prod_eq]
    hP_mod_pos := fun _ => pow_pos hD_prod_pos _
    hP_mod_supp := fun j p hp => by
      have hp_dvd : p.val ∣ pr.D_prod := p.property.dvd_of_dvd_pow hp
      rw [pr.hD_prod_eq] at hp_dvd
      obtain ⟨q, hq_mem, hq_dvd⟩ := (p.property.prime.dvd_finsetProd_iff (fun q : Nat.Primes => q.val)).mp hp_dvd
      have hval_eq : p.val = q.val := (Nat.prime_dvd_prime_iff_eq p.property q.property).mp hq_dvd
      have : p = q := Subtype.ext hval_eq
      rwa [this]
    hP_mod_dvd_pow := fun j p hp => by
      dsimp only [P_mod]; rw [pr.hD_prod_eq]
      exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val) hp) _
    hP_mod_step := fun j a₀ p hp => by
      dsimp only [P_mod]; rw [pr.hD_prod_eq]
      have hpow : (∏ q ∈ S_P, q.val) ^ (j + a₀ + 1) = (∏ q ∈ S_P, q.val) ^ (j + 1) * (∏ q ∈ S_P, q.val) ^ a₀ := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val) hp) a₀)
    hP_mod_dvd := fun j a₀ => pow_dvd_pow pr.D_prod (by omega)
    T_M := (l : ℝ) ^ 300
    T_P := (l : ℝ) ^ 200
    H_orig := (l : ℝ) ^ 250
    hT_M_pos := by positivity
    hT_P_pos := by positivity
    hH_orig_pos := by positivity
    hT_M_eq := rfl
    hT_P_eq := rfl
    hH_orig_eq := rfl
    hT_P_le_H := pow_le_pow_right₀ (by linarith only [hG_ge4]) (by norm_num)
    hT_P_top := pr.hTP_top
    hH_orig_top := pr.hH_top
    W_α := W_α
    hW_α_ge := fun α => (pr.ha_wide (c_res α) (hc_res_le α)).1
    hW_α_le := fun α => (pr.ha_wide (c_res α) (hc_res_le α)).2
    W_bar := W_bar
    hW_bar_eq := rfl
    d_α := d_α
    hd_α_nn := fun α => add_nonneg (by positivity) (Finset.sum_nonneg fun p _ => (hx_hp p.1).2.2 (α p))
    hd_α_ge := fun α => le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => (hx_hp p.1).2.2 (α p))
    hd_α_upper := fun α => by
      have hsum : (∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (α p)) ≤ (l : ℝ) * h_star := by
        have h1 : (∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (α p)) ≤
            ((Fintype.card {p : Fin l // p ≠ p_sel} : ℕ) : ℝ) * h_star :=
          (Finset.sum_le_sum fun p _ => (hx_hp p.1).1 (α p)).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        have hcard : Fintype.card {p : Fin l // p ≠ p_sel} ≤ l := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
        exact h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hh_star.le)
      dsimp only [d_α]; linarith only [hsum, pr.hD_base_upper]
    hd_α_le := fun α => by
      have hsum : (∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (α p)) + h_star ≤ (l : ℝ) * h_star := by
        have h1 : (∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (α p)) ≤
            ((Fintype.card {p : Fin l // p ≠ p_sel} : ℕ) : ℝ) * h_star :=
          (Finset.sum_le_sum fun p _ => (hx_hp p.1).1 (α p)).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        have hcard : Fintype.card {p : Fin l // p ≠ p_sel} + 1 = l := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
        have hc : ((Fintype.card {p : Fin l // p ≠ p_sel} : ℕ) : ℝ) + 1 = (l : ℝ) := by exact_mod_cast hcard
        have hmul : ((Fintype.card {p : Fin l // p ≠ p_sel} : ℕ) : ℝ) * h_star + h_star = (l : ℝ) * h_star := by
          rw [← hc]; ring
        linarith only [h1, hmul]
      have hG6 : (0 : ℝ) ≤ (l : ℝ) ^ 6 := by positivity
      have hb0 : (0 : ℝ) ≤ h_star * Real.sqrt (l : ℝ) * (Real.log (l : ℝ)) ^ 2 := by positivity
      dsimp only [d_α]; linarith only [hsum, hG6, hb0, pr.hD_base_hi]
    d_bar := d_bar
    hd_bar_eq := rfl
    ℓ_old := ℓ_old
    hℓ_old_nn := fun α p => by
      dsimp only [ℓ_old]; rw [← hold_props.1 (symRest α) p]
      exact Finset.sum_nonneg fun o _ => (old_D_nom α p o).len_pos.le
    hℓ_old_le := fun α p => pr.hsub_old_le g₀ hg₀ (symRest α) p
    b_L := fun j => (Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod j : ℝ))
    hb_L_eq := fun _ => rfl
    err := ε_tol
    herr_nn := hε_tol.le
    hε_decay := pr.herr_eps_decay
    EnvX_ty := arr_X.X × rb_X.U
    EnvZ_ty := arr_Z.X × rb_Z.U
    A_X := A_X
    A_Z := A_Z
    bg_X := fun s => TwoBand.Calibration.Period.background rb_X.C s
    bg_Z := fun s => TwoBand.Calibration.Period.background rb_Z.C s
    hbg_X_approx := fun s => TwoBand.Calibration.Period.approx_background rb_X.C s
    hbg_Z_approx := fun s => TwoBand.Calibration.Period.approx_background rb_Z.C s
    hbg_X_unif := fun δ hδ => approx_background_uniform_scale rb_X.C hδ
    hbg_Z_unif := fun δ hδ => approx_background_uniform_scale rb_Z.C hδ
    x_leaf := x_leaf
    hx_leaf_typed := hx_leaf_typed
    z_leaf := z_leaf
    hz_leaf_typed := hz_leaf_typed
    x_prime := x_prime
    hx_prime_typed := hx_prime_typed
    z_prime := z_prime
    hz_prime_typed := hz_prime_typed
    H_norm := (l : ℝ) ^ 105
    hH_norm_nn := by positivity
    hH_norm_le := le_rfl
    hx_leaf_norm := hx_leaf_norm
    hz_leaf_norm := hz_leaf_norm
    hx_prime_norm := hx_prime_norm
    hz_prime_norm := hz_prime_norm
    hx_rms := fun i α p => by
      let sym_i (j : Fin l) : Fin (k + 1) :=
        (𝒜_full (levelOf l j)).sym (ord_full (levelOf l j) (embed_D (Fin.castAdd (k + r) (Fin.castAdd r i), α) (levelOf l j)))
      have huavg (d : Fin pr.a.q) (ρ : K →+* ℂ) :
          uniformAverage (fun w : arr_X.X × rb_X.U => ‖ρ (x_leaf (Fin.castAdd r i) α p d w : K)‖ ^ 2) =
          uniformAverage (fun x : (pkt_X (Fin.castAdd r i, α)).X =>
            ‖ρ (((pkt_X (Fin.castAdd r i, α)).R (p, d)).z x : K)‖ ^ 2) :=
        uniformAverage_pi_prod_eq pkt_X (Fin.castAdd r i, α) (fun x => ‖ρ (((pkt_X (Fin.castAdd r i, α)).R (p, d)).z x : K)‖ ^ 2)
      simp_rw [huavg]
      have hsq_eq :
          (𝔼 d : Fin pr.a.q, 𝔼 ρ : K →+* ℂ,
            uniformAverage (fun x : (pkt_X (Fin.castAdd r i, α)).X =>
              ‖ρ (((pkt_X (Fin.castAdd r i, α)).R (p, d)).z x : K)‖ ^ 2)) =
          (packetRms (pkt_X (Fin.castAdd r i, α)) (fun d => (p, d))) ^ 2 := by
        rw [packetRms_eq, Real.sq_sqrt]
        exact Finset.expect_nonneg fun d _ => Finset.expect_nonneg fun ρ _ => by
          unfold uniformAverage; exact Finset.expect_nonneg fun _ _ => sq_nonneg _
      rw [hsq_eq]
      have hrms_nn : 0 ≤ packetRms (pkt_X (Fin.castAdd r i, α)) (fun d => (p, d)) := Real.sqrt_nonneg _
      refine pow_le_pow_left₀ hrms_nn ?_ 2
      have hmom := subprogram_nominal_moment pr.U pr.a pr.ta
        (l ^ 100 - l ^ 2 * (Finset.univ.filter fun q : Fin l =>
          (𝒜_full q).isRes (ord_full q (embed_D (Fin.castAdd (k + r) (Fin.castAdd r i), α) q)) = true).card)
        (fun q => Real.log q.share) cand_sel sym_i hg₀ p pr.hε2 pr.hC_corr_nn rfl rfl rfl
        (pr.ha_wide _ ((Finset.card_filter_le (Finset.univ : Finset (Fin l)) _).trans_eq (Fintype.card_fin l))).1
      refine hmom.trans (Real.exp_le_exp.mpr ?_)
      rw [hX_cres (Fin.castAdd r i) α,
        subNominalLength_selected_decomp (actSlots slots) (actSlots_disj slots hdisj) pr.U sym_i hg₀ p]
      have hold_eq : oldNominalLen pr.U sym_i g₀ hg₀ p = ℓ_old α p := by
        unfold ℓ_old oldNominalLen
        congr 1
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j_e _ => ?_
        dsimp only [sym_i]; rw [hX_sym_early (Fin.castAdd r i) α j]
      have hsel_i : sym_i l_sel = ⟨i.val + 1, by omega⟩ := by
        have h := hX_sym_sel (Fin.castAdd r i) α
        dsimp only [sym_i]; rw [h, dite_eq_left (by simp [i.isLt])]; apply Fin.ext; simp
      have hcurr_eq :
          (if h : 0 < (sym_i l_sel).val then
            leafWeight (actSlots slots) ⟨(sym_i l_sel).val - 1, by have := (sym_i l_sel).isLt; omega⟩ p else 0) =
          leafWeight slots i p := by
        have hpos : 0 < (sym_i l_sel).val := by rw [hsel_i]; exact Nat.succ_pos i.val
        rw [dite_eq_left hpos, leafWeight_actSlots]
        congr 1; apply Fin.ext; simp [hsel_i]
      have he_r : (pr.e : ℝ) = (Module.finrank ℚ K : ℝ) := congrArg Nat.cast pr.he_eq
      rw [hold_eq, hcurr_eq, he_r, pr.ha_eps]
      linarith only [pr.herr_moment p]
    OldIdx := OldIdx
    old_g := old_g
    old_D_nom := old_D_nom
    allOldBands := allOldBands
    hallOld_mem := fun α p o => Finset.mem_filter.mpr
      ⟨hallOld_raw_mem (symRest α) p o, hold_props.2.1 (symRest α) p o⟩
    hallOld_card := hallOld_card
    hallOld_idx_card := fun α p => (hOldIdx_card_le α p).trans pr.hallOld_card_bd
    hallOld_freq := fun D hD => (Finset.mem_filter.mp hD).2.1
    hallOld_len := fun D hD => (Finset.mem_filter.mp hD).2.2
    hold_sum_len := fun α p => hold_props.1 (symRest α) p
    T_old_marks_X := T_old_marks_X
    hT_old_marks_X_eq := rfl
    T_curr_marks_X := T_curr_marks_X
    hT_curr_marks_X_eq := rfl
    T_marks_X := T_old_marks_X + T_curr_marks_X
    hT_marks_X_eq := rfl
    hT_old_marks_X_fee := hfee_old_common.1.trans pr.herr_therm_fee.1
    T_marks_Z := T_marks_Z
    hT_marks_Z_eq := rfl
    hT_marks_Z_fee := hfee_old_common.2.trans pr.herr_therm_fee.1
    T_pref_X := T_pref_X
    hT_pref_X_eq := fun _ => rfl
    T_basal_X := T_basal_X
    hT_basal_X_eq := rfl
    T_base_X := T_base_X
    hT_base_X_eq := fun _ => rfl
    T_pref_Z := T_pref_Z
    hT_pref_Z_eq := fun _ => rfl
    T_basal_Z := T_basal_Z
    hT_basal_Z_eq := rfl
    T_base_Z := T_base_Z
    hT_base_Z_eq := fun _ => rfl
    cap_old_marks := cap_old_marks
    hcap_old_marks_eq := rfl
    cap_curr_marks := cap_curr_marks
    hcap_curr_marks_eq := rfl
    -- (1) Marker jet supply on `x_prime` WITHOUT `b.energy` assumption!
    jet_supply_X_primed := fun {v κ L} _ {Pr b T} hReady {m} hm τ {s} hs W z hsee_bg {s_M} hs_M
        hsee_m u hu_g i D hD_scale hord hTH α d => by
      let s_set : Finset (Fin (k + r) × Rest) := Finset.univ.image fun β : Rest => (Fin.castAdd r i, β)
      have hsum_eq :
          (fun i_w w => ∑ j ∈ s_set, M_rest α j.2 * rb_X.out (z i_w w) (j, d)) =
          (fun i_w w => x_prime (Fin.castAdd r i) α d (z i_w w)) := by
        funext i_w w
        dsimp only [s_set, x_prime]
        rw [Finset.sum_image (fun β₁ _ β₂ _ h => congrArg Prod.snd h)]
      rw [← hsum_eq]
      refine lem_C1_marker_finished_primed_scaled_unclipped pr.a pr.ta arr_X
        (fun w p d' => (w, p, d')) (fun w p d' => hsec_X w p d') rb_X
        hReady hm τ hs W z hsee_bg s_set (fun j => M_rest α j.2) ((slots u).marked i)
        hord D pr.hε_tree (mul_nonneg hs_M (by positivity)) hTH ?_ d
      intro j hj p hmk d_q
      obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hj
      -- Extract the `(i, β, p, d_q, u)` summand from `T_curr_marks_X.scale s_M`!
      let D_leaf : Band := enlargeBand ε (Real.exp_pos _).le
        (((slots u).band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)
      have hD_leaf_eq : D_leaf =
          enlargeBand ε (le_trans (by have := pr.ta.η_pos; positivity) pr.hε_tree)
            (D.scale (p.share * freq v κ m)
              (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos))) := by
        dsimp only [D_leaf]; congr 1
        rw [← hD_scale]
        apply Band.ext <;> (simp only [Band.lo_scale, Band.hi_scale]; ring)
      let term : Test K A_X :=
        Test.win (Win.marker (pr.ta.leafSec p)
          (fun w => (runAut (slots u).g) (x_leaf (Fin.castAdd r i) β p d_q w))
          (fun _ _ h => congrArg (runAut (slots u).g) (hx_leaf_typed (Fin.castAdd r i) β p d_q h)))
          D_leaf (s_M * (l : ℝ) ^ 300)
      have hterm_le : term.read L ≤ (T_curr_marks_X.scale s_M).read L := by
        dsimp only [T_curr_marks_X, term, D_leaf, Test.win]
        simp_rw [map_sum, Test.scale_run, Test.read_sum]
        refine le_trans ?_ (Finset.le_sup (f := fun i' : Fin k => _) (Finset.mem_univ i))
        refine le_trans ?_ (Finset.le_sup (f := fun β' : Rest => _) (Finset.mem_univ β))
        refine le_trans ?_ (Finset.le_sup (f := fun p' : LeafPath tree => _) (Finset.mem_univ p))
        refine le_trans ?_ (Finset.le_sup (f := fun d' : Fin pr.a.q => _) (Finset.mem_univ d_q))
        exact Finset.le_sup (s := Finset.univ.filter fun u' : ι_s => (slots u').marked i p = true)
          (f := fun u' : ι_s => (Test.run (Cmd.win (Win.marker (pr.ta.leafSec p)
            (fun w => (runAut (slots u').g) (x_leaf (Fin.castAdd r i) β p d_q w))
            (fun _ _ h => congrArg (runAut (slots u').g) (hx_leaf_typed (Fin.castAdd r i) β p d_q h)))
            (enlargeBand ε (Real.exp_pos _).le (((slots u').band.scale κ₀ (Real.exp_pos _)).scale p.share p.share_pos)))
            (s_M * (l : ℝ) ^ 300)).read L)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmk⟩)
      have hsees_term : W.Sees (term.read L) z := (Read.le_iff.mp hterm_le) W z hsee_m
      rw [← hD_leaf_eq]
      have hprof := (TwoBand.Calibration.Period.sees (v := v) (κ := κ) (L := L)
        (hz := hx_leaf_typed (Fin.castAdd r i) β p d_q)
        (m := ⟨(runAut (slots u).g).toRingHom, D_leaf⟩) (T := s_M * (l : ℝ) ^ 300)).mp hsees_term
      have hprof' : L.RealizesProfile W (.full (pr.ta.leafSec p))
          (rise 0 (s_M * (l : ℝ) ^ 300) (D_leaf : Set ℝ))
          (fun a w => (runAut (slots u).g) ((arr_X.R ((Fin.castAdd r i, β), p, d_q)).z (z a w).1)) := hprof.2
      rw [hu_g] at hprof'
      exact hprof'
    -- (2a) Prior saturation on `X`
    prior_sat_X := fun j hj => by
      have hPL_pos : 0 < P_mod j := pow_pos hD_prod_pos _
      have hPL_ne : NeZero (P_mod j) := ⟨hPL_pos.ne'⟩
      let c_X (ν : Word_X) : ℕ :=
        (Finset.univ.filter fun p : Fin l => (𝒜_X p).isRes (ord_X p (ν p)) = true).card
      have hc_X_le (ν : Word_X) : c_X ν ≤ l :=
        (Finset.card_filter_le (Finset.univ : Finset (Fin l)) _).trans_eq (Fintype.card_fin l)
      let pkt_X_pi (ν : Word_X) : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin pr.a.q) :=
        TwoBand.Calibration.Period.Schedule.CorrectedRoute.finishAt
          (subprogram pr.U Prod.fst (fun p => Real.log p.share) cand_sel
            (fun j' => (𝒜_X (levelOf l j')).sym (ord_X (levelOf l j') (ν (levelOf l j')))) (g₀ + 1))
          (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * c_X ν))
      let run_X_pi (ν : Word_X) := thmC_canonRun pr (pkt_X_pi ν)
        (exists_canonRun pr (c_X ν) (hc_X_le ν) (g₀ + 1) hg₀ cand_sel
          (fun j' => (𝒜_X (levelOf l j')).sym (ord_X (levelOf l j') (ν (levelOf l j')))))
      have hD_prod_dvd_step : pr.D_prod ∣ pr.D_step := by
        rw [pr.hD_step_eq]; split_ifs with h
        · exact dvd_rfl
        · have : pr.D_prod = 1 := by omega
          rw [this]; exact one_dvd _
      have hfac : ∀ p ∈ (P_mod j).primeFactors, p ∣ pr.M_excl * pr.q_split.v.resPrime.val := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        exact ((hp_pr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)).trans
          (hD_prod_dvd_step.trans (by rw [pr.hM_excl_eq]; exact dvd_mul_right _ _))).trans (dvd_mul_right _ _)
      have hcal := tensor_uniform_calibration (U := pr.U) pr.hPB (Real.exp_pos _).le
        pr.hM_excl_pos (by rw [pr.hbad_eq]; exact Finset.subset_insert _ _)
        pr.q_split.v.resPrime.property (by rw [pr.hbad_eq]; exact Finset.mem_insert_self _ _)
        pr.hq_gt_R pr.a pr.ta (fun ν : Word_X => l ^ 100 - l ^ 2 * c_X ν)
        (fun ν => pr.ha_H0 _ (Nat.sub_le _ _))
        (fun p => Real.log p.share) pr.hshift cand_sel
        (fun ν j' => (𝒜_X (levelOf l j')).sym (ord_X (levelOf l j') (ν (levelOf l j'))))
        (g₀ + 1) hg₀ M_XZ_fac
        hM_fac_XZ_det run_X_pi P (P_L := P_mod j) (t := 0) (T_P := (l : ℝ) ^ 200)
        le_rfl (by positivity) (pow_le_pow_right₀ (by linarith only [hG_ge4]) (by norm_num))
        hPL_pos hfac (fun ν => pr.hPL_dvd j hj (c_X ν) (hc_X_le ν))
      simp only [zero_mul, sub_zero] at hcal
      -- Relate `((k + r) : ℝ) * tensorCost` on `Word_X` to `(bg_X 1).net P.C (T_marks_X + T_pref_X j) / denom - ...`!
      let M_1 : Matrix (Fin (k + r) × Rest) (Fin (k + r) × Rest) (𝓞 K) :=
        Matrix.of fun w₁ w₂ => (1 : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2
      let rb_X_pi : TwoBand.Calibration.Period.Original (piMarkerState pkt_X_pi).R pr.a.δ pr.ta
          (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) :=
        (family_of_runs run_X_pi).choose
      have htc_eq :
          tensorCost (piMarkerState pkt_X_pi) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
              rb_X_pi P ((l : ℝ) ^ 300)
              M_XZ_fac
              (P_mod j) ((l : ℝ) ^ 200) (fun _ => 0) =
          matCost arr_X (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) rb_X P ((l : ℝ) ^ 300)
              M_1 (P_mod j) ((l : ℝ) ^ 200) (fun _ => 0) := by
        rw [← matCost_eq_tensorCost]
        have hpkt_X_eq (ν : Word_X) : pkt_X_pi ν = pkt_X (e_X_pi ν) :=
          congrArg₂ TwoBand.Calibration.Period.Schedule.CorrectedRoute.finishAt
            (congrArg (fun s => subprogram pr.U Prod.fst (fun p => Real.log p.share) cand_sel s (g₀ + 1)) (hpkt_X_pi ν).1)
            (congrArg (fun c => rawState pr.a pr.ta (l ^ 100 - l ^ 2 * c)) (hpkt_X_pi ν).2)
        refine matCost_reindex_equiv e_X_pi _ _ hpkt_X_eq
          (fun _ => pr.a.S.M) (fun _ => pr.a.S.M) (fun _ => rfl) run_X_pi run_X
          (fun ν => thmC_canonRun_heq pr _ _ (hpkt_X_eq ν))
          (tensorMat _) M_1
          (fun ν₁ ν₂ => by
            unfold tensorMat; simp only [Matrix.of_apply, M_1]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p_sel)]
            congr 1
            · dsimp only [M_XZ_fac]; simp only [↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e_X_pi]; rfl
            · refine Finset.prod_bij (fun p hp => (⟨p, (Finset.mem_erase.mp hp).1⟩ : {q : Fin l // q ≠ p_sel}))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun p _ => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, Subtype.eta p p.2⟩)
                (fun p hp => ?_)
              have hp' : p ≠ p_sel := (Finset.mem_erase.mp hp).1
              dsimp only [M_XZ_fac]; simp only [hp', ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, e_X_pi]
              congr 1)
          P (P_mod j) ((l : ℝ) ^ 200) _ _ (fun _ => rfl)
      have hnet_eq :
          (TwoBand.Calibration.Period.background rb_X.C 1).net P.C ((T_old_marks_X + T_curr_marks_X) + T_pref_X j) =
          TwoBand.Calibration.Period.relative rb_X (TwoBand.Calibration.Period.before arr_X.R ((l : ℝ) ^ 300))
            (TwoBand.Calibration.Period.outputs (matOutputs M_1 (P_mod j) (fun _ => 0) ((l : ℝ) ^ 200)) rb_X.typed) P.C := by
        have hread {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) :
            ((T_old_marks_X + T_curr_marks_X) + T_pref_X j).read L =
            ((TwoBand.Calibration.Period.before arr_X.R ((l : ℝ) ^ 300)).pull Env.local_fst +
              TwoBand.Calibration.Period.outputs (matOutputs M_1 (P_mod j) (fun _ => 0) ((l : ℝ) ^ 200)) rb_X.typed).read L := by
          rw [← hbefore_X_eq, hX_id.2.2 L (P_L := P_mod j) ((l : ℝ) ^ 200)]
          rw [Test.read_add, Test.read_add]
          apply congrArg (_ ⊔ ·)
          simp only [TwoBand.Calibration.Period.outputs, Fintype.sum_sum_type, Test.read_add]
          have hbot1 : (∑ jk : (Fin (k + r) × Rest) × Fin pr.a.q,
              (fullOutputs (K := K) (P_mod j) 0 ((l : ℝ) ^ 200) (.inl jk)).test rb_X.typed).read L = ⊥ := by
            rw [Test.read_sum]; refine le_bot_iff.mp (Finset.sup_le fun _ _ => ?_)
            rw [TwoBand.Calibration.Period.Output.test_read]; change Read.tap (up (0 : ℝ)) _ ≤ ⊥; rw [up_zero, Read.tap_zero]
          have hbot2 : (∑ jk : (Fin (k + r) × Rest) × Fin pr.a.q,
              (matOutputs M_1 (P_mod j) (fun _ => 0) ((l : ℝ) ^ 200) (.inl jk)).test rb_X.typed).read L = ⊥ := by
            rw [Test.read_sum]; refine le_bot_iff.mp (Finset.sup_le fun _ _ => ?_)
            rw [TwoBand.Calibration.Period.Output.test_read]; change Read.tap (up (0 : ℝ)) _ ≤ ⊥; rw [up_zero, Read.tap_zero]
          rw [hbot1, hbot2, bot_sup_eq, bot_sup_eq]
          exact congrArg (Test.read L) (Finset.sum_congr rfl fun ⟨_, _⟩ _ => rfl)
        exact le_antisymm
          (background_net_mono (TwoBand.Calibration.Period.approx_background rb_X.C 1) P.C_transfer fun L => le_of_eq (hread L))
          (background_net_mono (TwoBand.Calibration.Period.approx_background rb_X.C 1) P.C_transfer fun L => le_of_eq (hread L).symm)
      have hrel_alg :
          (TwoBand.Calibration.Period.background rb_X.C 1).net P.C ((T_old_marks_X + T_curr_marks_X) + T_pref_X j) / denom -
            ((cap_old_marks + cap_curr_marks) / denom +
              ((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * Real.log (P_mod j : ℝ) * (l : ℝ) ^ 200) =
          ((k + r : ℕ) : ℝ) * matCost arr_X (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) rb_X P ((l : ℝ) ^ 300)
            M_1 (P_mod j) ((l : ℝ) ^ 200) (fun _ => 0) := by
        rw [hnet_eq]
        unfold matCost TwoBand.Calibration.Period.normalized
        rw [hbudget_X]
        have hm : (Fintype.card (Fin (k + r) × Rest) : ℝ) * (pr.a.q : ℝ) * I₀.mass =
            ((k + r : ℕ) : ℝ) * denom := by
          rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; dsimp only [denom]; ring
        rw [hm, mul_sub, ← mul_div_assoc,
          mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hkr_pos.ne' : ((k + r : ℕ) : ℝ) ≠ 0), sub_div]; ring
      rw [hrel_alg, ← htc_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (k + r))]
      refine (mul_le_mul_of_nonneg_left hcal (Nat.cast_nonneg (k + r))).trans ?_
      have hcard_pos : (0 : ℝ) < (Fintype.card Word_X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, mul_div_assoc', div_le_iff₀ hcard_pos, Finset.mul_sum]
      calc ∑ ν : Word_X, ((k + r : ℕ) : ℝ) * _
          ≤ ∑ _ν : Word_X, ε_tol := Finset.sum_le_sum fun ν _ => by
            have herr := (thmC_canonRun_spec pr (pkt_X_pi ν)
              (exists_canonRun pr (c_X ν) (hc_X_le ν) (g₀ + 1) hg₀ cand_sel _)).1
            have hpr := pr.herr_prior (c_X ν) (hc_X_le ν)
            exact (mul_le_mul_of_nonneg_left (by linarith only [herr]) (Nat.cast_nonneg (k + r))).trans hpr
        _ = ε_tol * (Fintype.card Word_X : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    -- (2b) Prior saturation on `Z`
    prior_sat_Z := fun j hj => by
      have hPL_pos : 0 < P_mod j := pow_pos hD_prod_pos _
      have hPL_ne : NeZero (P_mod j) := ⟨hPL_pos.ne'⟩
      let c_Z (ν : Word_Z) : ℕ :=
        (Finset.univ.filter fun p : Fin l => (𝒜_Z p).isRes (ord_Z p (ν p)) = true).card
      have hc_Z_le (ν : Word_Z) : c_Z ν ≤ l :=
        (Finset.card_filter_le (Finset.univ : Finset (Fin l)) _).trans_eq (Fintype.card_fin l)
      let pkt_Z_pi (ν : Word_Z) : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin pr.a.q) :=
        TwoBand.Calibration.Period.Schedule.CorrectedRoute.finishAt
          (subprogram pr.U Prod.fst (fun p => Real.log p.share) cand_sel
            (fun j' => (𝒜_Z (levelOf l j')).sym (ord_Z (levelOf l j') (ν (levelOf l j')))) (g₀ + 1))
          (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * c_Z ν))
      let run_Z_pi (ν : Word_Z) := thmC_canonRun pr (pkt_Z_pi ν)
        (exists_canonRun pr (c_Z ν) (hc_Z_le ν) (g₀ + 1) hg₀ cand_sel
          (fun j' => (𝒜_Z (levelOf l j')).sym (ord_Z (levelOf l j') (ν (levelOf l j')))))
      have hD_prod_dvd_step : pr.D_prod ∣ pr.D_step := by
        rw [pr.hD_step_eq]; split_ifs with h
        · exact dvd_rfl
        · have : pr.D_prod = 1 := by omega
          rw [this]; exact one_dvd _
      have hfac : ∀ p ∈ (P_mod j).primeFactors, p ∣ pr.M_excl * pr.q_split.v.resPrime.val := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        exact ((hp_pr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)).trans
          (hD_prod_dvd_step.trans (by rw [pr.hM_excl_eq]; exact dvd_mul_right _ _))).trans (dvd_mul_right _ _)
      have hcal := tensor_uniform_calibration (U := pr.U) pr.hPB (Real.exp_pos _).le
        pr.hM_excl_pos (by rw [pr.hbad_eq]; exact Finset.subset_insert _ _)
        pr.q_split.v.resPrime.property (by rw [pr.hbad_eq]; exact Finset.mem_insert_self _ _)
        pr.hq_gt_R pr.a pr.ta (fun ν : Word_Z => l ^ 100 - l ^ 2 * c_Z ν)
        (fun ν => pr.ha_H0 _ (Nat.sub_le _ _))
        (fun p => Real.log p.share) pr.hshift cand_sel
        (fun ν j' => (𝒜_Z (levelOf l j')).sym (ord_Z (levelOf l j') (ν (levelOf l j'))))
        (g₀ + 1) hg₀ M_XZ_fac
        hM_fac_XZ_det run_Z_pi P (P_L := P_mod j) (t := 0) (T_P := (l : ℝ) ^ 200)
        le_rfl (by positivity) (pow_le_pow_right₀ (by linarith only [hG_ge4]) (by norm_num))
        hPL_pos hfac (fun ν => pr.hPL_dvd j hj (c_Z ν) (hc_Z_le ν))
      simp only [zero_mul, sub_zero] at hcal
      let M_1 : Matrix (Fin (k + r) × Rest) (Fin (k + r) × Rest) (𝓞 K) :=
        Matrix.of fun w₁ w₂ => (1 : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2
      let rb_Z_pi : TwoBand.Calibration.Period.Original (piMarkerState pkt_Z_pi).R pr.a.δ pr.ta
          (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) :=
        (family_of_runs run_Z_pi).choose
      have htc_eq :
          tensorCost (piMarkerState pkt_Z_pi) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
              rb_Z_pi P ((l : ℝ) ^ 300)
              M_XZ_fac
              (P_mod j) ((l : ℝ) ^ 200) (fun _ => 0) =
          matCost arr_Z (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) rb_Z P ((l : ℝ) ^ 300)
              M_1 (P_mod j) ((l : ℝ) ^ 200) (fun _ => 0) := by
        rw [← matCost_eq_tensorCost]
        have hpkt_Z_eq (ν : Word_Z) : pkt_Z_pi ν = pkt_Z (e_Z_pi ν) :=
          congrArg₂ TwoBand.Calibration.Period.Schedule.CorrectedRoute.finishAt
            (congrArg (fun s => subprogram pr.U Prod.fst (fun p => Real.log p.share) cand_sel s (g₀ + 1)) (hpkt_Z_pi ν).1)
            (congrArg (fun c => rawState pr.a pr.ta (l ^ 100 - l ^ 2 * c)) (hpkt_Z_pi ν).2)
        refine matCost_reindex_equiv e_Z_pi _ _ hpkt_Z_eq
          (fun _ => pr.a.S.M) (fun _ => pr.a.S.M) (fun _ => rfl) run_Z_pi run_Z
          (fun ν => thmC_canonRun_heq pr _ _ (hpkt_Z_eq ν))
          (tensorMat _) M_1
          (fun ν₁ ν₂ => by
            unfold tensorMat; simp only [Matrix.of_apply, M_1]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p_sel)]
            congr 1
            · dsimp only [M_XZ_fac]; simp only [↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e_Z_pi, e_X_pi]; rfl
            · refine Finset.prod_bij (fun p hp => (⟨p, (Finset.mem_erase.mp hp).1⟩ : {q : Fin l // q ≠ p_sel}))
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun p _ => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, Subtype.eta p p.2⟩)
                (fun p hp => ?_)
              have hp' : p ≠ p_sel := (Finset.mem_erase.mp hp).1
              dsimp only [M_XZ_fac]; simp only [hp', ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, e_Z_pi, e_X_pi]
              congr 1)
          P (P_mod j) ((l : ℝ) ^ 200) _ _ (fun _ => rfl)
      have hnet_eq :
          (TwoBand.Calibration.Period.background rb_Z.C 1).net P.C (T_marks_Z + T_pref_Z j) =
          TwoBand.Calibration.Period.relative rb_Z (TwoBand.Calibration.Period.before arr_Z.R ((l : ℝ) ^ 300))
            (TwoBand.Calibration.Period.outputs (matOutputs M_1 (P_mod j) (fun _ => 0) ((l : ℝ) ^ 200)) rb_Z.typed) P.C := by
        have hread {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) :
            (T_marks_Z + T_pref_Z j).read L =
            ((TwoBand.Calibration.Period.before arr_Z.R ((l : ℝ) ^ 300)).pull Env.local_fst +
              TwoBand.Calibration.Period.outputs (matOutputs M_1 (P_mod j) (fun _ => 0) ((l : ℝ) ^ 200)) rb_Z.typed).read L := by
          rw [← hbefore_Z_eq, hZ_id.2.2 L (P_L := P_mod j) ((l : ℝ) ^ 200)]
          rw [Test.read_add, Test.read_add]
          apply congrArg (_ ⊔ ·)
          simp only [TwoBand.Calibration.Period.outputs, Fintype.sum_sum_type, Test.read_add]
          have hbot1 : (∑ jk : (Fin (k + r) × Rest) × Fin pr.a.q,
              (fullOutputs (K := K) (P_mod j) 0 ((l : ℝ) ^ 200) (.inl jk)).test rb_Z.typed).read L = ⊥ := by
            rw [Test.read_sum]; refine le_bot_iff.mp (Finset.sup_le fun _ _ => ?_)
            rw [TwoBand.Calibration.Period.Output.test_read]; change Read.tap (up (0 : ℝ)) _ ≤ ⊥; rw [up_zero, Read.tap_zero]
          have hbot2 : (∑ jk : (Fin (k + r) × Rest) × Fin pr.a.q,
              (matOutputs M_1 (P_mod j) (fun _ => 0) ((l : ℝ) ^ 200) (.inl jk)).test rb_Z.typed).read L = ⊥ := by
            rw [Test.read_sum]; refine le_bot_iff.mp (Finset.sup_le fun _ _ => ?_)
            rw [TwoBand.Calibration.Period.Output.test_read]; change Read.tap (up (0 : ℝ)) _ ≤ ⊥; rw [up_zero, Read.tap_zero]
          rw [hbot1, hbot2, bot_sup_eq, bot_sup_eq]
          exact congrArg (Test.read L) (Finset.sum_congr rfl fun ⟨_, _⟩ _ => rfl)
        exact le_antisymm
          (background_net_mono (TwoBand.Calibration.Period.approx_background rb_Z.C 1) P.C_transfer fun L => le_of_eq (hread L))
          (background_net_mono (TwoBand.Calibration.Period.approx_background rb_Z.C 1) P.C_transfer fun L => le_of_eq (hread L).symm)
      have hrel_alg :
          (TwoBand.Calibration.Period.background rb_Z.C 1).net P.C (T_marks_Z + T_pref_Z j) / denom -
            (cap_old_marks / denom +
              ((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * Real.log (P_mod j : ℝ) * (l : ℝ) ^ 200) =
          ((k + r : ℕ) : ℝ) * matCost arr_Z (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) rb_Z P ((l : ℝ) ^ 300)
            M_1 (P_mod j) ((l : ℝ) ^ 200) (fun _ => 0) := by
        rw [hnet_eq]
        unfold matCost TwoBand.Calibration.Period.normalized
        rw [hbudget_Z]
        have hm : (Fintype.card (Fin (k + r) × Rest) : ℝ) * (pr.a.q : ℝ) * I₀.mass =
            ((k + r : ℕ) : ℝ) * denom := by
          rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; dsimp only [denom]; ring
        rw [hm, mul_sub, ← mul_div_assoc,
          mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hkr_pos.ne' : ((k + r : ℕ) : ℝ) ≠ 0), sub_div]; ring
      rw [hrel_alg, ← htc_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (k + r))]
      refine (mul_le_mul_of_nonneg_left hcal (Nat.cast_nonneg (k + r))).trans ?_
      have hcard_pos : (0 : ℝ) < (Fintype.card Word_Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, mul_div_assoc', div_le_iff₀ hcard_pos, Finset.mul_sum]
      calc ∑ ν : Word_Z, ((k + r : ℕ) : ℝ) * _
          ≤ ∑ _ν : Word_Z, ε_tol := Finset.sum_le_sum fun ν _ => by
            have herr := (thmC_canonRun_spec pr (pkt_Z_pi ν)
              (exists_canonRun pr (c_Z ν) (hc_Z_le ν) (g₀ + 1) hg₀ cand_sel _)).1
            have hpr := pr.herr_prior (c_Z ν) (hc_Z_le ν)
            exact (mul_le_mul_of_nonneg_left (by linarith only [herr]) (Nat.cast_nonneg (k + r))).trans hpr
        _ = ε_tol * (Fintype.card Word_Z : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    -- (3) Pure test cost on difference forms `M_diff = [[I, -L_row], [0, I]]`
    pure_test_cost := by
      intro M_diff h_pure hh_pure y_row hy T_row_pure
      let M_pure : Matrix (Fin N) (Fin N) (𝓞 K) :=
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M_diff 0 0 1)
      have hdet_diff : IsUnit M_diff.det := by
        have h1 : (diffFormMatrix L_row).det = 1 := by unfold diffFormMatrix; simp
        rw [Matrix.det_reindex_self, h1]; exact isUnit_one
      have hdet_pure : IsUnit M_pure.det := by
        rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
        exact hdet_diff
      have hbd_pure : ∀ (ρ : K →+* ℂ) a b, ‖ρ (M_pure a b : K)‖ ≤ pr.B_M := by
        intro ρ a b
        have hsum_nn : 0 ≤ ∑ i : Fin k, ∑ j : Fin r, ∑ ρ' : K →+* ℂ, ‖ρ' (L_row i j : K)‖ :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
        have h1_le : (1 : ℝ) ≤ pr.B_M := thmC_BM_ge1 pr
        dsimp only [M_pure, Matrix.reindex_apply, Matrix.submatrix_apply]
        cases finSumFinEquiv.symm a with
        | inl a1 =>
          cases finSumFinEquiv.symm b with
          | inl b1 =>
            simp only [Matrix.fromBlocks_apply₁₁, M_diff, Matrix.reindex_apply, Matrix.submatrix_apply, diffFormMatrix]
            cases finSumFinEquiv.symm a1 with
            | inl i =>
              cases finSumFinEquiv.symm b1 with
              | inl i' =>
                simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
                split_ifs
                · simp only [map_one, norm_one]; exact h1_le
                · simp only [map_zero, norm_zero]; exact zero_le_one.trans h1_le
              | inr j =>
                simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, map_neg, norm_neg]
                have hle : ‖ρ (L_row i j : K)‖ ≤ ∑ i' : Fin k, ∑ j' : Fin r, ∑ ρ' : K →+* ℂ, ‖ρ' (L_row i' j' : K)‖ :=
                  le_trans (Finset.single_le_sum (f := fun ρ' : K →+* ℂ => ‖ρ' (L_row i j : K)‖)
                      (fun _ _ => norm_nonneg _) (Finset.mem_univ ρ))
                    (le_trans (Finset.single_le_sum (f := fun j' : Fin r => ∑ ρ' : K →+* ℂ, ‖ρ' (L_row i j' : K)‖)
                        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j))
                      (Finset.single_le_sum (f := fun i' : Fin k => ∑ j' : Fin r, ∑ ρ' : K →+* ℂ, ‖ρ' (L_row i' j' : K)‖)
                        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)))
                rw [pr.hB_M_eq]; exact (by linarith only [hle] : ‖ρ (L_row i j : K)‖ ≤ 1 + _).trans (le_max_right _ _)
            | inr j =>
              cases finSumFinEquiv.symm b1 with
              | inl _ => simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero, norm_zero]; exact zero_le_one.trans h1_le
              | inr j' =>
                simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
                split_ifs
                · simp only [map_one, norm_one]; exact h1_le
                · simp only [map_zero, norm_zero]; exact zero_le_one.trans h1_le
          | inr _ => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, map_zero, norm_zero]; exact zero_le_one.trans h1_le
        | inr a2 =>
          cases finSumFinEquiv.symm b with
          | inl _ => simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero, norm_zero]; exact zero_le_one.trans h1_le
          | inr b2 =>
            simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
            split_ifs
            · simp only [map_one, norm_one]; exact h1_le
            · simp only [map_zero, norm_zero]; exact zero_le_one.trans h1_le
      let h_pad : Fin N → ℝ := fun idx => match finSumFinEquiv.symm idx with | .inl i => h_pure i | .inr _ => 0
      have hh_pad : (∀ i, h_pad i ≤ h_star) ∧ Antitone h_pad ∧ ∀ i, 0 ≤ h_pad i := by
        refine ⟨fun idx => ?_, fun a b hab => ?_, fun idx => ?_⟩
        · dsimp only [h_pad]; cases finSumFinEquiv.symm idx with
          | inl i => exact hh_pure.1 i
          | inr _ => exact hh_star.le
        · dsimp only [h_pad]
          cases ha : finSumFinEquiv.symm a with
          | inl ia =>
            have ha' : a = finSumFinEquiv (.inl ia) := (Equiv.symm_apply_eq finSumFinEquiv).mp ha
            cases hb : finSumFinEquiv.symm b with
            | inl ib =>
              have hb' : b = finSumFinEquiv (.inl ib) := (Equiv.symm_apply_eq finSumFinEquiv).mp hb
              exact hh_pure.2.1 (by rw [ha', hb'] at hab; exact hab)
            | inr _ => exact hh_pure.2.2 ia
          | inr ia =>
            have ha' : a = finSumFinEquiv (.inr ia) := (Equiv.symm_apply_eq finSumFinEquiv).mp ha
            cases hb : finSumFinEquiv.symm b with
            | inl ib =>
              have hb' : b = finSumFinEquiv (.inl ib) := (Equiv.symm_apply_eq finSumFinEquiv).mp hb
              rw [ha', hb'] at hab
              exact absurd (show (k + r) + ia.val ≤ ib.val from hab) (by have := ib.isLt; omega)
            | inr _ => exact le_rfl
        · dsimp only [h_pad]; cases finSumFinEquiv.symm idx with
          | inl i => exact hh_pure.2.2 i
          | inr _ => exact le_rfl
      have hpol := hc_sel M_pure hdet_pure hbd_pure h_pad hh_pad
      have hterm_eq (l_idx : Fin l) :
          ((TwoBand.Calibration.Period.background rb_X.C 1).net P.C (T_base_X l_idx.val + T_row_pure) -
              (TwoBand.Calibration.Period.background rb_X.C 1).net P.C (T_base_X l_idx.val)) / denom -
            (predictor M_diff (scaleX K (rowWeight slots))
                ((Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod l_idx.val : ℝ))) h_pure -
              ∑ j : Fin r, h_pure (Fin.natAdd k j) * pivotWidth L_row slots j) =
          ((N : ℝ) *
            (matCost (piMarkerState pkt_D) (fun w p d => (w, p, d)) (fun _ => pr.a.S.M)
                (family_of_runs run_D).choose P ((l : ℝ) ^ 300)
                (Matrix.of fun w₁ w₂ : Fin N × Rest => M_pure w₁.1 w₂.1 * ∏ p : {p : Fin l // p ≠ p_sel}, x_sel.M_fac p.1 (w₁.2 p) (w₂.2 p))
                (P_mod l_idx.val) ((l : ℝ) ^ 200) (fun w => d_α w.2 + h_pad w.1) -
             matCost (piMarkerState pkt_D) (fun w p d => (w, p, d)) (fun _ => pr.a.S.M)
                (family_of_runs run_D).choose P ((l : ℝ) ^ 300)
                (Matrix.of fun w₁ w₂ : Fin N × Rest => (1 : Matrix (Fin N) (Fin N) (𝓞 K)) w₁.1 w₂.1 * ∏ p : {p : Fin l // p ≠ p_sel}, x_sel.M_fac p.1 (w₁.2 p) (w₂.2 p))
                (P_mod l_idx.val) ((l : ℝ) ^ 200) (fun w => d_α w.2))) -
          (∑ j : Fin N, h_pad j *
            (((Module.finrank ℚ K : ℝ) * (pr.a.width (l ^ 100) - Real.log (P_mod l_idx.val : ℝ)) -
              (Module.finrank ℚ K : ℝ) * D₀ * ∑ p ∈ Finset.univ.erase p_sel,
                (((Finset.univ.filter fun c : Fin (n_const p) => (𝒜_const p).isRes (ord_const p c) = true).card : ℝ) /
                  (n_const p : ℝ))) +
              gammaJ M_pure (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) j -
              factorPivotCount (actSlots slots) 𝒜_D (Equiv.refl _) true M_pure j)) := by
        have hPL_ne : NeZero (P_mod l_idx.val) := ⟨(pow_pos hD_prod_pos _).ne'⟩
        have hI_eq := hD_diff.1 M_diff hdet_diff (P_L := P_mod l_idx.val) ((l : ℝ) ^ 200) d_α h_pure hh_pure.2.2
        have hPi_eq :
            predictor M_diff (scaleX K (rowWeight slots))
                ((Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod l_idx.val : ℝ))) h_pure -
              ∑ j : Fin r, h_pure (Fin.natAdd k j) * pivotWidth L_row slots j =
            ∑ j : Fin N, h_pad j *
              (((Module.finrank ℚ K : ℝ) * (pr.a.width (l ^ 100) - Real.log (P_mod l_idx.val : ℝ)) -
                (Module.finrank ℚ K : ℝ) * D₀ * ∑ p ∈ Finset.univ.erase p_sel,
                  (((Finset.univ.filter fun c : Fin (n_const p) => (𝒜_const p).isRes (ord_const p c) = true).card : ℝ) /
                    (n_const p : ℝ))) +
                gammaJ M_pure (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) j -
                factorPivotCount (actSlots slots) 𝒜_D (Equiv.refl _) true M_pure j) := by
          have hbL_eq :
              (Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod l_idx.val : ℝ)) =
              (Module.finrank ℚ K : ℝ) * (pr.a.width (l ^ 100) - Real.log (P_mod l_idx.val : ℝ)) -
                (Module.finrank ℚ K : ℝ) * D₀ * ∑ p ∈ Finset.univ.erase p_sel,
                  (((Finset.univ.filter fun c : Fin (n_const p) => (𝒜_const p).isRes (ord_const p c) = true).card : ℝ) /
                    (n_const p : ℝ)) := by
            rw [hW_bar_eq]; ring
          rw [← hbL_eq, ← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
          have hpad_r (f : Fin (k + r) → ℝ) : (∑ j : Fin (k + r), h_pad (finSumFinEquiv (.inr j)) * f j) = 0 :=
            Finset.sum_eq_zero fun j _ => by dsimp only [h_pad]; rw [finSumFinEquiv.symm_apply_apply]; exact zero_mul _
          rw [hpad_r, add_zero]
          have hpad_l (j : Fin (k + r)) : h_pad (finSumFinEquiv (.inl j)) = h_pure j := by
            dsimp only [h_pad]; rw [finSumFinEquiv.symm_apply_apply]
          simp_rw [hpad_l, mul_sub, Finset.sum_sub_distrib]
          refine congrArg₂ (· - ·) ?_ ?_
          · unfold predictor
            refine Finset.sum_congr rfl fun j _ => ?_
            have hS_eq : factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀ =
                fun idx => match finSumFinEquiv.symm idx with
                  | .inl a => scaleX K (rowWeight slots) a
                  | .inr _ => Real.exp (-D₀) := by
              funext idx
              refine (congrFun (factorScale_actSlots slots 𝒜_D (Equiv.refl _) true D₀) idx).trans ?_
              cases hidx : finSumFinEquiv.symm idx with
              | inl a =>
                have heq := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx; subst heq
                exact (thmCAlphabetD_factorScale_inl slots D₀ a).trans (by simp)
              | inr a =>
                have heq := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx; subst heq
                exact (thmCAlphabetD_factorScale_inr slots D₀ a).trans (by simp)
            have hgam : gammaJ M_diff (scaleX K (rowWeight slots)) j =
                gammaJ M_pure (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) (finSumFinEquiv (.inl j)) := by
              have hg1 := (gammaJ_fromBlocks_diag_inl M_diff (scaleX K (rowWeight slots)) (fun _ => Real.exp (-D₀)) j).symm
              refine hg1.trans (congrArg (fun S => gammaJ M_pure S (finSumFinEquiv (.inl j))) ?_)
              funext idx
              rw [hS_eq]
              dsimp only
              cases finSumFinEquiv.symm idx <;> rfl
            rw [hgam]
          · have hpiv := pure_block_pivot_identity L_row (actSlots slots) (fun u => hind u.1)
            symm
            rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
            have hk0 : (∑ i : Fin k, h_pure (finSumFinEquiv (.inl i)) *
                factorPivotCount (actSlots slots) 𝒜_D (Equiv.refl _) true M_pure
                  (finSumFinEquiv (.inl (finSumFinEquiv (.inl i))))) = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [hpiv.1 i, mul_zero]
            rw [hk0, zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hpiv.2 j, pivotWidth_actSlots]; rfl
        dsimp only [T_base_X]
        rw [← hbefore_X_eq, ← hI_eq, hPi_eq]
        refine congrArg₂ (· - ·) (congrArg ((N : ℝ) * ·) (congrArg₂ (· - ·) ?_ ?_)) rfl
        · exact matCost_eq_of_run_spec pkt_D (fun _ => pr.a.S.M) run_D _ _
            (family_of_runs run_D).choose_spec (family_of_runs run_D).choose_spec _ _
            (fun w₁ w₂ => by simp only [Matrix.of_apply, M_rest, M_pure]) P _ _ _ _
            (fun w => by dsimp only [h_pad]; cases finSumFinEquiv.symm w.1 <;> rfl)
        · exact matCost_eq_of_run_spec pkt_D (fun _ => pr.a.S.M) run_D _ _
            (family_of_runs run_D).choose_spec (family_of_runs run_D).choose_spec _ _
            (fun w₁ w₂ => by simp only [Matrix.of_apply, M_rest]) P _ _ _ _ (fun _ => rfl)
      simp_rw [hterm_eq]
      have hmix_nn : 0 ≤ h_star * ((k + r : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) / 2) *
          Real.log (1 + Real.exp (-2 * D₀)) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Real.exp_pos (-2 * D₀)]))
      have hpm := pr.herr_pol_mix
      dsimp only [N, k_x, D₀, thmCD0] at hpol hpm hmix_nn ⊢
      linarith only [hpol, hpm, hmix_nn]
    -- (4) Mixed test cost uniformly over unimodular `M₀` with `‖ρ (M₀ i j)‖ ≤ G`
    mixed_test_cost := by
      intro M₀ hdet₀ hbd₀ h_mix hh_mix xz_row hxz T_row_mixed
      let M_mix : Matrix (Fin N) (Fin N) (𝓞 K) :=
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M₀ M₀ 0 1)
      have hdet_mix : IsUnit M_mix.det := by
        rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
        exact hdet₀
      have hbd_mix : ∀ (ρ : K →+* ℂ) a b, ‖ρ (M_mix a b : K)‖ ≤ pr.B_M := by
        intro ρ a b
        have hG_le : (l : ℝ) ≤ pr.B_M := by rw [pr.hB_M_eq]; exact le_max_left _ _
        have h1_le : (1 : ℝ) ≤ pr.B_M := thmC_BM_ge1 pr
        dsimp only [M_mix, Matrix.reindex_apply, Matrix.submatrix_apply]
        cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b
        · simp only [Matrix.fromBlocks_apply₁₁]; exact (hbd₀ ρ _ _).trans hG_le
        · simp only [Matrix.fromBlocks_apply₁₂]; exact (hbd₀ ρ _ _).trans hG_le
        · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero, norm_zero]
          exact zero_le_one.trans h1_le
        · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          split_ifs
          · simp only [map_one, norm_one]; exact h1_le
          · simp only [map_zero, norm_zero]; exact zero_le_one.trans h1_le
      let h_pad : Fin N → ℝ := fun idx => match finSumFinEquiv.symm idx with | .inl i => h_mix i | .inr _ => 0
      have hh_pad : (∀ i, h_pad i ≤ h_star) ∧ Antitone h_pad ∧ ∀ i, 0 ≤ h_pad i := by
        refine ⟨fun idx => ?_, fun a b hab => ?_, fun idx => ?_⟩
        · dsimp only [h_pad]; cases finSumFinEquiv.symm idx with
          | inl i => exact hh_mix.1 i
          | inr _ => exact hh_star.le
        · dsimp only [h_pad]
          cases ha : finSumFinEquiv.symm a with
          | inl ia =>
            have ha' := (Equiv.symm_apply_eq finSumFinEquiv).mp ha
            cases hb : finSumFinEquiv.symm b with
            | inl ib =>
              have hb' := (Equiv.symm_apply_eq finSumFinEquiv).mp hb
              exact hh_mix.2.1 (by rw [ha', hb'] at hab; exact hab)
            | inr _ => exact hh_mix.2.2 ia
          | inr ia =>
            have ha' := (Equiv.symm_apply_eq finSumFinEquiv).mp ha
            cases hb : finSumFinEquiv.symm b with
            | inl ib =>
              have hb' := (Equiv.symm_apply_eq finSumFinEquiv).mp hb
              rw [ha', hb'] at hab
              exact absurd (show (k + r) + ia.val ≤ ib.val from hab) (by have := ib.isLt; omega)
            | inr _ => exact le_rfl
        · dsimp only [h_pad]; cases finSumFinEquiv.symm idx with
          | inl i => exact hh_mix.2.2 i
          | inr _ => exact le_rfl
      have hpol := hc_sel M_mix hdet_mix hbd_mix h_pad hh_pad
      have hS_eq : factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀ =
          fun idx => match finSumFinEquiv.symm idx with
            | .inl a => scaleX K (rowWeight slots) a
            | .inr _ => Real.exp (-D₀) := by
        funext idx
        refine (congrFun (factorScale_actSlots slots 𝒜_D (Equiv.refl _) true D₀) idx).trans ?_
        cases hidx : finSumFinEquiv.symm idx with
        | inl a =>
          have heq := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx; subst heq
          exact (thmCAlphabetD_factorScale_inl slots D₀ a).trans (by simp)
        | inr a =>
          have heq := (Equiv.symm_apply_eq finSumFinEquiv).mp hidx; subst heq
          exact (thmCAlphabetD_factorScale_inr slots D₀ a).trans (by simp)
      have hSx_ge1 (j : Fin (k + r)) : 1 ≤ scaleX K (rowWeight slots) j := by
        unfold scaleX
        cases finSumFinEquiv.symm j with
        | inl i =>
          refine Real.one_le_exp (div_nonneg ?_ (Nat.cast_nonneg _))
          exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun u _ => by
            split_ifs; exact (slots u).band.len_pos.le; exact le_rfl
        | inr _ => exact le_rfl
      have hPi_diff (l_idx : Fin l) :
          |(∑ j : Fin N, h_pad j *
              (((Module.finrank ℚ K : ℝ) * (pr.a.width (l ^ 100) - Real.log (P_mod l_idx.val : ℝ)) -
                (Module.finrank ℚ K : ℝ) * D₀ * ∑ p ∈ Finset.univ.erase p_sel,
                  (((Finset.univ.filter fun c : Fin (n_const p) => (𝒜_const p).isRes (ord_const p c) = true).card : ℝ) /
                    (n_const p : ℝ))) +
                gammaJ M_mix (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) j -
                factorPivotCount (actSlots slots) 𝒜_D (Equiv.refl _) true M_mix j)) -
            predictor M₀ (scaleX K (rowWeight slots))
              ((Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod l_idx.val : ℝ))) h_mix| ≤
          h_star * ((k + r : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀)) := by
        have hbL_eq :
            (Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod l_idx.val : ℝ)) =
            (Module.finrank ℚ K : ℝ) * (pr.a.width (l ^ 100) - Real.log (P_mod l_idx.val : ℝ)) -
              (Module.finrank ℚ K : ℝ) * D₀ * ∑ p ∈ Finset.univ.erase p_sel,
                (((Finset.univ.filter fun c : Fin (n_const p) => (𝒜_const p).isRes (ord_const p c) = true).card : ℝ) /
                  (n_const p : ℝ)) := by rw [hW_bar_eq]; ring
        rw [← hbL_eq, ← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        have hpad_r (f : Fin (k + r) → ℝ) : (∑ j : Fin (k + r), h_pad (finSumFinEquiv (.inr j)) * f j) = 0 :=
          Finset.sum_eq_zero fun j _ => by dsimp only [h_pad]; rw [finSumFinEquiv.symm_apply_apply]; exact zero_mul _
        rw [hpad_r, add_zero]
        have hterm (j : Fin (k + r)) :
            h_pad (finSumFinEquiv (.inl j)) *
                ((Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod l_idx.val : ℝ)) +
                  gammaJ M_mix (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) (finSumFinEquiv (.inl j)) -
                  factorPivotCount (actSlots slots) 𝒜_D (Equiv.refl _) true M_mix (finSumFinEquiv (.inl j))) -
              h_mix j * ((Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod l_idx.val : ℝ)) +
                gammaJ M₀ (scaleX K (rowWeight slots)) j) =
            h_mix j * (gammaJ M_mix (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) (finSumFinEquiv (.inl j)) -
              gammaJ M₀ (scaleX K (rowWeight slots)) j) := by
          have hp0 : factorPivotCount (actSlots slots) 𝒜_D (Equiv.refl _) true M_mix (finSumFinEquiv (.inl j)) = 0 :=
            mixed_test_pivot_zero (actSlots slots) 𝒜_D (Equiv.refl _)
              (fun j' => by
                change (if h : (Fin.natAdd (k + r) j').val < k then (⟨(Fin.natAdd (k + r) j').val + 1, by omega⟩ : Fin (k + 1)) else 0) = 0
                exact dite_eq_right (by simp only [Fin.val_natAdd]; omega))
              M₀ hdet₀ j
          have hpl : h_pad (finSumFinEquiv (.inl j)) = h_mix j := by
            dsimp only [h_pad]; rw [finSumFinEquiv.symm_apply_apply]
          rw [hp0, hpl]; ring
        unfold predictor
        rw [← Finset.sum_sub_distrib]
        have hsum_term :
            ∑ j : Fin (k + r),
              (h_pad (finSumFinEquiv (.inl j)) *
                  ((Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod l_idx.val : ℝ)) +
                    gammaJ M_mix (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) (finSumFinEquiv (.inl j)) -
                    factorPivotCount (actSlots slots) 𝒜_D (Equiv.refl _) true M_mix (finSumFinEquiv (.inl j))) -
                h_mix j * ((Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod l_idx.val : ℝ)) +
                  gammaJ M₀ (scaleX K (rowWeight slots)) j)) =
            ∑ j : Fin (k + r),
              h_mix j * (gammaJ M_mix (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) (finSumFinEquiv (.inl j)) -
                gammaJ M₀ (scaleX K (rowWeight slots)) j) :=
          Finset.sum_congr rfl fun j _ => hterm j
        rw [hsum_term]
        have hpt (j : Fin (k + r)) :
            (0 : ℝ) ≤ h_mix j * (gammaJ M_mix (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) (finSumFinEquiv (.inl j)) -
                gammaJ M₀ (scaleX K (rowWeight slots)) j) ∧
            h_mix j * (gammaJ M_mix (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) (finSumFinEquiv (.inl j)) -
                gammaJ M₀ (scaleX K (rowWeight slots)) j) ≤
              h_star * (((Module.finrank ℚ K : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀))) := by
          have hg := mixed_test_gamma_approx M₀ hdet₀ (scaleX K (rowWeight slots)) hSx_ge1 D₀ j
          have hge : ∀ (S₁ S₂ : Fin N → ℝ), (∀ idx, S₁ idx = S₂ idx) →
              (0 ≤ gammaJ M_mix S₁ (finSumFinEquiv (.inl j)) - gammaJ M₀ (scaleX K (rowWeight slots)) j ∧
               gammaJ M_mix S₁ (finSumFinEquiv (.inl j)) - gammaJ M₀ (scaleX K (rowWeight slots)) j ≤
                 ((Module.finrank ℚ K : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀))) →
              (0 ≤ gammaJ M_mix S₂ (finSumFinEquiv (.inl j)) - gammaJ M₀ (scaleX K (rowWeight slots)) j ∧
               gammaJ M_mix S₂ (finSumFinEquiv (.inl j)) - gammaJ M₀ (scaleX K (rowWeight slots)) j ≤
                 ((Module.finrank ℚ K : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀))) := by
            intro S₁ S₂ hS; rw [funext hS]; exact id
          have hg' := hge _ (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀)
            (fun idx => by rw [hS_eq]; dsimp only; cases finSumFinEquiv.symm idx <;> rfl) hg
          exact ⟨mul_nonneg (hh_mix.2.2 j) hg'.1, mul_le_mul (hh_mix.1 j) hg'.2 hg'.1 hh_star.le⟩
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => (hpt j).1)]
        calc ∑ j : Fin (k + r), _ ≤ ∑ _j : Fin (k + r), (h_star * (((Module.finrank ℚ K : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀)))) :=
              Finset.sum_le_sum fun j _ => (hpt j).2
          _ = h_star * ((k + r : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hI_eq (l_idx : Fin l) :
          ((bgProd (TwoBand.Calibration.Period.background rb_X.C 1) (TwoBand.Calibration.Period.background rb_Z.C 1)).net P.C
              ((T_base_X l_idx.val).pull Env.local_fst + (T_base_Z l_idx.val).pull Env.local_snd + T_row_mixed) -
            ((TwoBand.Calibration.Period.background rb_X.C 1).net P.C (T_base_X l_idx.val) +
              (TwoBand.Calibration.Period.background rb_Z.C 1).net P.C (T_base_Z l_idx.val))) / denom =
          (N : ℝ) *
            (matCost (piMarkerState pkt_D) (fun w p d => (w, p, d)) (fun _ => pr.a.S.M)
                (family_of_runs run_D).choose P ((l : ℝ) ^ 300)
                (Matrix.of fun w₁ w₂ : Fin N × Rest => M_mix w₁.1 w₂.1 * ∏ p : {p : Fin l // p ≠ p_sel}, x_sel.M_fac p.1 (w₁.2 p) (w₂.2 p))
                (P_mod l_idx.val) ((l : ℝ) ^ 200) (fun w => d_α w.2 + h_pad w.1) -
             matCost (piMarkerState pkt_D) (fun w p d => (w, p, d)) (fun _ => pr.a.S.M)
                (family_of_runs run_D).choose P ((l : ℝ) ^ 300)
                (Matrix.of fun w₁ w₂ : Fin N × Rest => (1 : Matrix (Fin N) (Fin N) (𝓞 K)) w₁.1 w₂.1 * ∏ p : {p : Fin l // p ≠ p_sel}, x_sel.M_fac p.1 (w₁.2 p) (w₂.2 p))
                (P_mod l_idx.val) ((l : ℝ) ^ 200) (fun w => d_α w.2)) := by
        have hPL_ne : NeZero (P_mod l_idx.val) := ⟨(pow_pos hD_prod_pos _).ne'⟩
        have h2 := hD_diff.2 M₀ hdet₀ (P_L := P_mod l_idx.val) ((l : ℝ) ^ 200) d_α h_mix hh_mix.2.2
        dsimp only [T_base_X, T_base_Z]
        rw [← hbefore_X_eq, ← hbefore_Z_eq, ← h2]
        refine congrArg ((N : ℝ) * ·) (congrArg₂ (· - ·) ?_ ?_)
        · exact matCost_eq_of_run_spec pkt_D (fun _ => pr.a.S.M) run_D _ _
            (family_of_runs run_D).choose_spec (family_of_runs run_D).choose_spec _ _
            (fun w₁ w₂ => by simp only [Matrix.of_apply, M_rest, M_mix]) P _ _ _ _
            (fun w => by dsimp only [h_pad]; cases finSumFinEquiv.symm w.1 <;> rfl)
        · exact matCost_eq_of_run_spec pkt_D (fun _ => pr.a.S.M) run_D _ _
            (family_of_runs run_D).choose_spec (family_of_runs run_D).choose_spec _ _
            (fun w₁ w₂ => by simp only [Matrix.of_apply, M_rest]) P _ _ _ _ (fun _ => rfl)
      -- Combine `hpol` with `hPi_diff` via triangle inequality!
      simp_rw [hI_eq]
      let I_D (l_idx : Fin l) : ℝ := (N : ℝ) *
        (matCost (piMarkerState pkt_D) (fun w p d => (w, p, d)) (fun _ => pr.a.S.M)
            (family_of_runs run_D).choose P ((l : ℝ) ^ 300)
            (Matrix.of fun w₁ w₂ : Fin N × Rest => M_mix w₁.1 w₂.1 * ∏ p : {p : Fin l // p ≠ p_sel}, x_sel.M_fac p.1 (w₁.2 p) (w₂.2 p))
            (P_mod l_idx.val) ((l : ℝ) ^ 200) (fun w => d_α w.2 + h_pad w.1) -
         matCost (piMarkerState pkt_D) (fun w p d => (w, p, d)) (fun _ => pr.a.S.M)
            (family_of_runs run_D).choose P ((l : ℝ) ^ 300)
            (Matrix.of fun w₁ w₂ : Fin N × Rest => (1 : Matrix (Fin N) (Fin N) (𝓞 K)) w₁.1 w₂.1 * ∏ p : {p : Fin l // p ≠ p_sel}, x_sel.M_fac p.1 (w₁.2 p) (w₂.2 p))
            (P_mod l_idx.val) ((l : ℝ) ^ 200) (fun w => d_α w.2))
      let Pi_D (l_idx : Fin l) : ℝ := ∑ j : Fin N, h_pad j *
        (((Module.finrank ℚ K : ℝ) * (pr.a.width (l ^ 100) - Real.log (P_mod l_idx.val : ℝ)) -
          (Module.finrank ℚ K : ℝ) * D₀ * ∑ p ∈ Finset.univ.erase p_sel,
            (((Finset.univ.filter fun c : Fin (n_const p) => (𝒜_const p).isRes (ord_const p c) = true).card : ℝ) /
              (n_const p : ℝ))) +
          gammaJ M_mix (factorScale (actSlots slots) 𝒜_D (Equiv.refl _) true D₀) j -
          factorPivotCount (actSlots slots) 𝒜_D (Equiv.refl _) true M_mix j)
      let Phi_M (l_idx : Fin l) : ℝ :=
        predictor M₀ (scaleX K (rowWeight slots)) ((Module.finrank ℚ K : ℝ) * (W_bar - Real.log (P_mod l_idx.val : ℝ))) h_mix
      have hsplit : (𝔼 l_idx : Fin l, (I_D l_idx - Phi_M l_idx)) =
          (𝔼 l_idx : Fin l, (I_D l_idx - Pi_D l_idx)) + (𝔼 l_idx : Fin l, (Pi_D l_idx - Phi_M l_idx)) := by
        rw [← Finset.expect_add_distrib]
        exact Finset.expect_congr rfl fun l_idx _ => by ring
      have hexp_pi : |𝔼 l_idx : Fin l, (Pi_D l_idx - Phi_M l_idx)| ≤
          h_star * ((k + r : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀)) := by
        rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, abs_div,
          abs_of_pos hG_pos, div_le_iff₀ hG_pos]
        calc |∑ l_idx : Fin l, (Pi_D l_idx - Phi_M l_idx)|
            ≤ ∑ l_idx : Fin l, |Pi_D l_idx - Phi_M l_idx| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l_idx : Fin l, (h_star * ((k + r : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) / 2) * Real.log (1 + Real.exp (-2 * D₀))) :=
              Finset.sum_le_sum fun l_idx _ => hPi_diff l_idx
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      have htri : |𝔼 l_idx : Fin l, (I_D l_idx - Phi_M l_idx)| ≤
          |𝔼 l_idx : Fin l, (I_D l_idx - Pi_D l_idx)| + |𝔼 l_idx : Fin l, (Pi_D l_idx - Phi_M l_idx)| := by
        rw [hsplit]; exact abs_add_le _ _
      have hpm := pr.herr_pol_mix
      dsimp only [I_D, Pi_D, Phi_M, N, k_x, D₀, thmCD0] at hpol hexp_pi htri hpm ⊢
      linarith only [htri, hpol, hexp_pi, hpm]
    -- (5a) Reserve thermal agreement
    reserve_thermal := fun v j _ => (htherm_Z v j).trans pr.herr_therm_fee.1
    -- (5b) Reserve prefix extension
    reserve_prefix_ext := fun v a₀ ha₀_1 ha₀_max => by
      have ha₀_le : a₀ ≤ l := ha₀_max.trans (le_trans (le_max_right 4 a_max) pr.hl_ge)
      let M_Z_fac := M_XZ_fac
      let M_1 : Matrix (Fin (k + r) × Rest) (Fin (k + r) × Rest) (𝓞 K) :=
        Matrix.of fun w₁ w₂ => (1 : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 K)) w₁.1 w₂.1 * M_rest w₁.2 w₂.2
      let predZ (j : ℕ) : ℝ :=
        ((k + r : ℕ) : ℝ) * predictedCost (actSlots slots) 𝒜_Z n_Z ord_Z (fun p => decide (p.val < g₀ + 1))
          (pr.a.width (l ^ 100)) (Real.log (P_mod j : ℝ)) D₀ M_Z_fac (fun ν => d_α (polRestOf n_const p_sel ν))
      have hpred_step (j : ℕ) :
          predZ (j + a₀) - predZ j =
          -(((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) *
            Real.log ((P_mod (j + a₀) : ℝ) / (P_mod j : ℝ)) * d_bar) := by
        dsimp only [predZ]
        rw [← mul_sub]
        unfold predictedCost predictedWidth
        rw [← Finset.expect_sub_distrib]
        have hpt (ν : Word_Z) :
            d_α (polRestOf n_const p_sel ν) *
              ((Module.finrank ℚ K : ℝ) * (pr.a.width (l ^ 100) - Real.log (P_mod (j + a₀) : ℝ)) +
                ∑ p : Fin l, (gammaJ (M_Z_fac p) (factorScale (actSlots slots) (𝒜_Z p) (ord_Z p) (decide (p.val < g₀ + 1)) D₀) (ν p) -
                  factorPivotCount (actSlots slots) (𝒜_Z p) (ord_Z p) (decide (p.val < g₀ + 1)) (M_Z_fac p) (ν p))) -
            d_α (polRestOf n_const p_sel ν) *
              ((Module.finrank ℚ K : ℝ) * (pr.a.width (l ^ 100) - Real.log (P_mod j : ℝ)) +
                ∑ p : Fin l, (gammaJ (M_Z_fac p) (factorScale (actSlots slots) (𝒜_Z p) (ord_Z p) (decide (p.val < g₀ + 1)) D₀) (ν p) -
                  factorPivotCount (actSlots slots) (𝒜_Z p) (ord_Z p) (decide (p.val < g₀ + 1)) (M_Z_fac p) (ν p))) =
            (-(Module.finrank ℚ K : ℝ) * Real.log ((P_mod (j + a₀) : ℝ) / (P_mod j : ℝ))) *
              d_α (polRestOf n_const p_sel ν) := by
          rw [Real.log_div (Nat.cast_ne_zero.mpr (pow_pos hD_prod_pos _).ne')
            (Nat.cast_ne_zero.mpr (pow_pos hD_prod_pos _).ne')]; ring
        simp_rw [hpt, ← Finset.mul_expect]
        have havg_d : (𝔼 ν : Word_Z, d_α (polRestOf n_const p_sel ν)) = d_bar := by
          rw [Fintype.expect_equiv e_Z_pi (fun ν => d_α (polRestOf n_const p_sel ν))
            (fun w : Fin (k + r) × Rest => d_α w.2) (fun _ => rfl)]
          dsimp only [d_bar]
          rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type]
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hkr_pos.ne' : ((k + r : ℕ) : ℝ) ≠ 0)]
        rw [havg_d]; ring
      have hdisc_Z (j : ℕ) (hj : j < l + a₀) :
          |((TwoBand.Calibration.Period.background rb_Z.C 1).net P.C (T_base_Z j) / denom -
              cap_old_marks / denom - ((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * Real.log (P_mod j : ℝ) * (l : ℝ) ^ 200) -
            predZ j| ≤ ((k + r : ℕ) : ℝ) * (l : ℝ) ^ (2 / 3 : ℝ) := by
        have hPL_ne : NeZero (P_mod j) := ⟨(pow_pos hD_prod_pos _).ne'⟩
        let c_Z (ν : Word_Z) : ℕ :=
          (Finset.univ.filter fun p : Fin l => (𝒜_Z p).isRes (ord_Z p (ν p)) = true).card
        have hc_Z_le (ν : Word_Z) : c_Z ν ≤ l :=
          (Finset.card_filter_le (Finset.univ : Finset (Fin l)) _).trans_eq (Fintype.card_fin l)
        let pkt_Z_pi (ν : Word_Z) : TwoBand.Calibration.Period.MarkerState K (LeafPath tree × Fin pr.a.q) :=
          TwoBand.Calibration.Period.Schedule.CorrectedRoute.finishAt
            (subprogram pr.U Prod.fst (fun p => Real.log p.share) cand_sel
              (fun j' => (𝒜_Z (levelOf l j')).sym (ord_Z (levelOf l j') (ν (levelOf l j')))) (g₀ + 1))
            (rawState pr.a pr.ta (l ^ 100 - l ^ 2 * c_Z ν))
        let run_Z_pi (ν : Word_Z) := thmC_canonRun pr (pkt_Z_pi ν)
          (exists_canonRun pr (c_Z ν) (hc_Z_le ν) (g₀ + 1) hg₀ cand_sel
            (fun j' => (𝒜_Z (levelOf l j')).sym (ord_Z (levelOf l j') (ν (levelOf l j')))))
        let h_p_Z (p : Fin l) (i : Fin (n_Z p)) : ℝ :=
          if hp : p = p_sel then 0
          else x_sel.h_p p (finCongr (by dsimp only [n_Z, updateSize]; rw [Function.update_of_ne hp]) i)
        have hd_eq (ν : Word_Z) : d_α (polRestOf n_const p_sel ν) = (l : ℝ) ^ 6 + ∑ p : Fin l, h_p_Z p (ν p) := by
          dsimp only [d_α]; congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p_sel), show h_p_Z p_sel (ν p_sel) = 0 from dite_eq_left rfl, zero_add]
          symm
          refine Finset.sum_bij (fun p hp => (⟨p, (Finset.mem_erase.mp hp).1⟩ : {q : Fin l // q ≠ p_sel}))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun p _ => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, Subtype.eta p p.2⟩)
            (fun p hp => ?_)
          have hp' : p ≠ p_sel := (Finset.mem_erase.mp hp).1
          dsimp only [h_p_Z]; rw [dite_eq_right hp']
          congr 1
        have hdisc := thmC_discrepancy_at pr hdisj hh_star 𝒜_Z n_Z ord_Z
          (fun p => by
            dsimp only [n_Z, updateSize]; by_cases hp : p = p_sel
            · subst hp; rw [Function.update_self]; omega
            · rw [Function.update_of_ne hp])
          hg₀ cand_sel M_Z_fac hM_fac_XZ_det hM_fac_XZ_bd
          (s := (l : ℝ) ^ 6)
          (by linarith only [show (0 : ℝ) ≤ (l : ℝ) ^ 6 by positivity])
          (by linarith only [show (0 : ℝ) ≤ (l : ℝ) ^ 6 by positivity])
          h_p_Z
          (fun p i₁ i₂ hle => by
            dsimp only [h_p_Z]; by_cases hp : p = p_sel
            · simp [hp]
            · simp only [hp, ↓reduceDIte]; exact (hx_hp p).2.1 hle)
          (fun p i => by
            dsimp only [h_p_Z]; by_cases hp : p = p_sel
            · simp [hp, hh_star.le]
            · simp only [hp, ↓reduceDIte]; exact ⟨(hx_hp p).2.2 _, (hx_hp p).1 _⟩)
          (j_mod := j) (lt_of_lt_of_le hj (Nat.add_le_add_left ha₀_max l)) P
        let rb_Z_pi : TwoBand.Calibration.Period.Original (piMarkerState pkt_Z_pi).R pr.a.δ pr.ta
            (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M) ((l : ℝ) ^ 250) :=
          (family_of_runs run_Z_pi).choose
        have htc_eq :
            tensorCost (piMarkerState pkt_Z_pi) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
                rb_Z_pi P ((l : ℝ) ^ 300) M_Z_fac (P_mod j) ((l : ℝ) ^ 200)
                (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, h_p_Z p (ν p)) =
            matCost arr_Z (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) rb_Z P ((l : ℝ) ^ 300)
                M_1 (P_mod j) ((l : ℝ) ^ 200) (fun w => d_α w.2) := by
          rw [← matCost_eq_tensorCost]
          have hpkt_Z_eq (ν : Word_Z) : pkt_Z_pi ν = pkt_Z (e_Z_pi ν) :=
            congrArg₂ TwoBand.Calibration.Period.Schedule.CorrectedRoute.finishAt
              (congrArg (fun s => subprogram pr.U Prod.fst (fun p => Real.log p.share) cand_sel s (g₀ + 1)) (hpkt_Z_pi ν).1)
              (congrArg (fun c => rawState pr.a pr.ta (l ^ 100 - l ^ 2 * c)) (hpkt_Z_pi ν).2)
          refine matCost_reindex_equiv e_Z_pi _ _ hpkt_Z_eq
            (fun _ => pr.a.S.M) (fun _ => pr.a.S.M) (fun _ => rfl) run_Z_pi run_Z
            (fun ν => thmC_canonRun_heq pr _ _ (hpkt_Z_eq ν))
            (tensorMat M_Z_fac) M_1
            (fun ν₁ ν₂ => by
              unfold tensorMat; simp only [Matrix.of_apply, M_1]
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p_sel)]
              congr 1
              · dsimp only [M_Z_fac, M_XZ_fac]; simp only [↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e_Z_pi, e_X_pi]; rfl
              · refine Finset.prod_bij (fun p hp => (⟨p, (Finset.mem_erase.mp hp).1⟩ : {q : Fin l // q ≠ p_sel}))
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun p _ => ⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩, Subtype.eta p p.2⟩)
                  (fun p hp => ?_)
                have hp' : p ≠ p_sel := (Finset.mem_erase.mp hp).1
                dsimp only [M_Z_fac, M_XZ_fac]; simp only [hp', ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, e_Z_pi, e_X_pi]
                congr 1)
            P (P_mod j) ((l : ℝ) ^ 200) _ _ (fun ν => (hd_eq ν).symm)
        have hnet_eq :
            (TwoBand.Calibration.Period.background rb_Z.C 1).net P.C (T_base_Z j) =
            TwoBand.Calibration.Period.relative rb_Z (TwoBand.Calibration.Period.before arr_Z.R ((l : ℝ) ^ 300))
              (TwoBand.Calibration.Period.outputs (matOutputs M_1 (P_mod j) (fun w => d_α w.2) ((l : ℝ) ^ 200)) rb_Z.typed) P.C :=
          le_antisymm
            (background_net_mono (TwoBand.Calibration.Period.approx_background rb_Z.C 1) P.C_transfer fun L => by
              have h := hZ_id.2.1 L (P_L := P_mod j) ((l : ℝ) ^ 200) d_α; dsimp only [T_base_Z]; rw [← hbefore_Z_eq]; exact le_of_eq h)
            (background_net_mono (TwoBand.Calibration.Period.approx_background rb_Z.C 1) P.C_transfer fun L => by
              have h := hZ_id.2.1 L (P_L := P_mod j) ((l : ℝ) ^ 200) d_α; dsimp only [T_base_Z]; rw [← hbefore_Z_eq]; exact le_of_eq h.symm)
        have hrel_alg :
            (TwoBand.Calibration.Period.background rb_Z.C 1).net P.C (T_base_Z j) / denom -
              cap_old_marks / denom - ((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * Real.log (P_mod j : ℝ) * (l : ℝ) ^ 200 =
            ((k + r : ℕ) : ℝ) * matCost arr_Z (fun w p d => (w, p, d)) (fun _ => pr.a.S.M) rb_Z P ((l : ℝ) ^ 300)
              M_1 (P_mod j) ((l : ℝ) ^ 200) (fun w => d_α w.2) := by
          rw [hnet_eq]
          unfold matCost TwoBand.Calibration.Period.normalized
          rw [hbudget_Z]
          have hm : (Fintype.card (Fin (k + r) × Rest) : ℝ) * (pr.a.q : ℝ) * I₀.mass =
              ((k + r : ℕ) : ℝ) * denom := by
            rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; dsimp only [denom]; ring
          rw [hm, mul_sub, ← mul_div_assoc,
          mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hkr_pos.ne' : ((k + r : ℕ) : ℝ) ≠ 0), sub_div]; ring
        rw [hrel_alg, ← htc_eq]
        dsimp only [predZ]
        simp_rw [hd_eq]
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (k + r))]
        have hdisc' :
            |tensorCost (piMarkerState pkt_Z_pi) (fun ν p d => (ν, p, d)) (fun _ => pr.a.S.M)
                rb_Z_pi P ((l : ℝ) ^ 300) M_Z_fac (P_mod j) ((l : ℝ) ^ 200)
                (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, h_p_Z p (ν p)) -
              predictedCost (actSlots slots) 𝒜_Z n_Z ord_Z (fun p => decide (p.val < g₀ + 1))
                (pr.a.width (l ^ 100)) (Real.log (P_mod j : ℝ)) D₀ M_Z_fac
                (fun ν => (l : ℝ) ^ 6 + ∑ p : Fin l, h_p_Z p (ν p))| ≤ (l : ℝ) ^ (2 / 3 : ℝ) := by
          dsimp only [pkt_Z_pi, c_Z, run_Z_pi, rb_Z_pi, P_mod, D₀]
          exact hdisc
        exact mul_le_mul_of_nonneg_left hdisc' (Nat.cast_nonneg (k + r))
      have hext := reserve_prefix_extension hl_pos ha₀_le P_mod (fun _ => pow_pos hD_prod_pos _)
        (fun j => (TwoBand.Calibration.Period.background rb_Z.C 1).net P.C (T_base_Z j) / denom)
        (fun j => (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z j) / denom)
        predZ (cap_old_marks / denom) hpred_step hdisc_Z
        (fun j _ => by rw [← sub_div, abs_div, abs_of_pos hdenom_pos]; exact htherm_Z v j)
      have ha₀_cast : (a₀ : ℝ) ≤ (a_max : ℝ) := Nat.cast_le.mpr ha₀_max
      have hterm_le : 2 * (a₀ : ℝ) * ((k + r : ℕ) : ℝ) * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) + 2 * therm_bd ≤
          2 * (a_max : ℝ) * ((k + r : ℕ) : ℝ) * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) + 2 * therm_bd :=
        add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha₀_cast (by norm_num))
            (Nat.cast_nonneg (k + r))) (by positivity)) hG_pos.le) le_rfl
      have hext' :
          |𝔼 l_idx : Fin l,
            (((TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z (l_idx.val + a₀)) -
                (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z l_idx.val)) / denom -
              ((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) *
                Real.log ((P_mod (l_idx.val + a₀) : ℝ) / (P_mod l_idx.val : ℝ)) * ((l : ℝ) ^ 200 - d_bar))| ≤
          2 * (a₀ : ℝ) * ((k + r : ℕ) : ℝ) * (l : ℝ) ^ (2 / 3 : ℝ) / (l : ℝ) + 2 * therm_bd := by
        simpa only [sub_div] using hext
      exact (hext'.trans hterm_le).trans pr.herr_therm_fee.2
    -- (5c) Reserve intermediate shortfall
    reserve_shortfall := fun v j a₀ M_mid _ h0m hm1 => by
      let I_tri := Fin (k + r) × Rest × Fin pr.a.q
      have hM1_ne : P_mod (j + a₀) ≠ 0 := (pow_pos hD_prod_pos _).ne'
      have hMm_pos : 0 < M_mid := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hM1_ne hm1)
      have hd_le_TP (t : I_tri) : d_α t.2.1 ≤ (l : ℝ) ^ 200 := by
        have hsum : (∑ p : {p : Fin l // p ≠ p_sel}, x_sel.h_p p.1 (t.2.1 p)) ≤ (l : ℝ) * h_star := by
          have h1 := (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => (hx_hp p.1).1 (t.2.1 p)).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
          have hcard : Fintype.card {p : Fin l // p ≠ p_sel} ≤ l := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
          exact h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hh_star.le)
        have hG6 : (0 : ℝ) ≤ (l : ℝ) ^ 6 := by positivity
        have hb0 : (0 : ℝ) ≤ h_star * Real.sqrt (l : ℝ) * (Real.log (l : ℝ)) ^ 2 := by positivity
        dsimp only [d_α]; linarith only [hsum, hG6, hb0, pr.hD_base_hi]
      have hκ₀_pos : 0 < κ₀ := Real.exp_pos _
      have hsh := reserve_prefix_shortfall_net (P.W_transfer v hκ₀_pos)
        (TwoBand.Calibration.Period.approx_background rb_Z.C 1) (Cut.full I₀)
        (fun t : I_tri => z_prime t.1 t.2.1 t.2.2) (fun t => hz_prime_typed t.1 t.2.1 t.2.2)
        (fun t => d_α t.2.1) ((l : ℝ) ^ 200) hd_le_TP h0m hm1 hM1_ne (T_base_Z j)
        (fun L ⟨i, α, d⟩ => by
          refine (Read.tapMod_dvd (hz_prime_typed i α d) (dvd_zero M_mid)).trans ?_
          dsimp only [T_base_Z, T_basal_Z]; rw [Test.read_add, Test.read_add]
          refine le_sup_of_le_right ?_
          simp_rw [Test.read_sum, Test.read_tap, Tap.read]
          refine le_trans ?_ (Finset.le_sup (f := fun i' : Fin (k + r) => _) (Finset.mem_univ i))
          refine le_trans ?_ (Finset.le_sup (f := fun α' : Rest => _) (Finset.mem_univ α))
          exact Finset.le_sup (f := fun d' : Fin pr.a.q => (Read.tapMod (Cut.full I₀) (d_α α) 0 (z_prime i α d') : Read L.series (fun _ => A_Z))) (Finset.mem_univ d))
        (fun L ⟨i, α, d⟩ => by
          refine (Read.tapMod_dvd (hz_prime_typed i α d) (dvd_zero (P_mod (j + a₀)))).trans ?_
          dsimp only [T_base_Z, T_basal_Z]; rw [Test.read_add, Test.read_add]
          refine le_sup_of_le_right ?_
          simp_rw [Test.read_sum, Test.read_tap, Tap.read]
          refine le_trans ?_ (Finset.le_sup (f := fun i' : Fin (k + r) => _) (Finset.mem_univ i))
          refine le_trans ?_ (Finset.le_sup (f := fun α' : Rest => _) (Finset.mem_univ α))
          exact Finset.le_sup (f := fun d' : Fin pr.a.q => (Read.tapMod (Cut.full I₀) (d_α α) 0 (z_prime i α d') : Read L.series (fun _ => A_Z))) (Finset.mem_univ d))
        (fun L ⟨i, α, d⟩ => by
          dsimp only [T_base_Z, T_pref_Z]; rw [Test.read_add, Test.read_add]
          refine le_sup_of_le_left (le_sup_of_le_right ?_)
          simp_rw [Test.read_sum, Test.read_tap, Tap.read]
          refine le_trans ?_ (Finset.le_sup (f := fun i' : Fin (k + r) => _) (Finset.mem_univ i))
          refine le_trans ?_ (Finset.le_sup (f := fun α' : Rest => _) (Finset.mem_univ α))
          exact Finset.le_sup (f := fun d' : Fin pr.a.q => (Read.tapMod (Cut.full I₀) ((l : ℝ) ^ 200) (P_mod j) (z_prime i α d') : Read L.series (fun _ => A_Z))) (Finset.mem_univ d))
      -- Show `tapQ = T_mid` and `(T_base_Z j + tapF).read L = (T_base_Z (j + a₀)).read L`!
      have htapQ_eq : (∑ t : I_tri, Test.tap ⟨Cut.full I₀, z_prime t.1 t.2.1 t.2.2, hz_prime_typed t.1 t.2.1 t.2.2, M_mid⟩ ((l : ℝ) ^ 200)) =
          ∑ i : Fin (k + r), ∑ α : Rest, ∑ d : Fin pr.a.q,
            Test.tap ⟨Cut.full I₀, z_prime i α d, hz_prime_typed i α d, M_mid⟩ ((l : ℝ) ^ 200) := by
        dsimp only [I_tri]; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
      have htapF_eq : (∑ t : I_tri, Test.tap ⟨Cut.full I₀, z_prime t.1 t.2.1 t.2.2, hz_prime_typed t.1 t.2.1 t.2.2, P_mod (j + a₀)⟩ ((l : ℝ) ^ 200)) =
          T_pref_Z (j + a₀) := by
        dsimp only [I_tri, T_pref_Z]; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
      have hpref_mono (L : ScaledModel v κ₀) : (T_pref_Z j).read L ≤ (T_pref_Z (j + a₀)).read L := by
        dsimp only [T_pref_Z]; simp_rw [Test.read_sum, Test.read_tap, Tap.read]
        refine Finset.sup_le fun i _ => Finset.sup_le fun α _ => Finset.sup_le fun d _ => ?_
        have hdvd : P_mod j ∣ P_mod (j + a₀) :=
          pow_dvd_pow pr.D_prod (Nat.add_le_add_right (Nat.le_add_right j a₀) 1)
        refine (Read.tapMod_dvd (hz_prime_typed i α d) hdvd).trans ?_
        refine le_trans ?_ (Finset.le_sup (f := fun i' : Fin (k + r) => _) (Finset.mem_univ i))
        refine le_trans ?_ (Finset.le_sup (f := fun α' : Rest => _) (Finset.mem_univ α))
        exact Finset.le_sup (f := fun d' : Fin pr.a.q => (Read.tapMod (Cut.full I₀) ((l : ℝ) ^ 200) (P_mod (j + a₀)) (z_prime i α d') : Read L.series (fun _ => A_Z))) (Finset.mem_univ d)
      have hnet_F : (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z j + T_pref_Z (j + a₀)) =
          (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z (j + a₀)) := by
        have hread (L : ScaledModel v κ₀) : (T_base_Z j + T_pref_Z (j + a₀)).read L = (T_base_Z (j + a₀)).read L := by
          dsimp only [T_base_Z]
          rw [Test.read_add, Test.read_add, Test.read_add, Test.read_add, Test.read_add]
          apply le_antisymm
          · exact sup_le (sup_le (sup_le (le_sup_of_le_left le_sup_left)
                (le_sup_of_le_left (le_sup_of_le_right (hpref_mono L)))) le_sup_right)
              (le_sup_of_le_left le_sup_right)
          · exact sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_left)) le_sup_right)
              (le_sup_of_le_left le_sup_right)
        exact le_antisymm
          (background_net_mono (TwoBand.Calibration.Period.approx_background rb_Z.C 1) (P.W_transfer v hκ₀_pos) fun L => le_of_eq (hread L))
          (background_net_mono (TwoBand.Calibration.Period.approx_background rb_Z.C 1) (P.W_transfer v hκ₀_pos) fun L => le_of_eq (hread L).symm)
      have hℓ_eq (M' : ℕ) (hM' : 0 < M') :
          (∑ t : I_tri, (Cut.full I₀).J.mass * ((l : ℝ) ^ 200 - d_α t.2.1) *
              ((Module.finrank ℚ K : ℝ) * (Real.log (M' : ℝ) - Real.log (P_mod j : ℝ)))) / denom =
          ((k + r : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) *
            Real.log ((M' : ℝ) / (P_mod j : ℝ)) * ((l : ℝ) ^ 200 - d_bar) := by
        rw [Real.log_div (Nat.cast_ne_zero.mpr hM'.ne') (Nat.cast_ne_zero.mpr (pow_pos hD_prod_pos _).ne')]
        dsimp only [I_tri]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Cut.full, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum_d : (∑ α : Rest, ((pr.a.q : ℝ) * (I₀.mass * ((l : ℝ) ^ 200 - d_α α) *
            ((Module.finrank ℚ K : ℝ) * (Real.log (M' : ℝ) - Real.log (P_mod j : ℝ)))))) =
            denom * ((Module.finrank ℚ K : ℝ) * (Real.log (M' : ℝ) - Real.log (P_mod j : ℝ)) * ((l : ℝ) ^ 200 - d_bar)) := by
          have hcardR : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          have hdbar : (∑ α : Rest, d_α α) = (Fintype.card Rest : ℝ) * d_bar := by
            dsimp only [d_bar]; rw [Finset.expect_eq_sum_div_card, Finset.card_univ, mul_div_cancel₀ _ hcardR.ne']
          have hpull : (∑ α : Rest, ((pr.a.q : ℝ) * (I₀.mass * ((l : ℝ) ^ 200 - d_α α) *
              ((Module.finrank ℚ K : ℝ) * (Real.log (M' : ℝ) - Real.log (P_mod j : ℝ)))))) =
              ((pr.a.q : ℝ) * I₀.mass * ((Module.finrank ℚ K : ℝ) * (Real.log (M' : ℝ) - Real.log (P_mod j : ℝ)))) *
                ∑ α : Rest, ((l : ℝ) ^ 200 - d_α α) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
          rw [hpull, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdbar]
          dsimp only [denom]; ring
        rw [hsum_d, ← mul_assoc, mul_comm ((k + r : ℕ) : ℝ) denom, mul_assoc, mul_div_cancel_left₀ _ hdenom_pos.ne']
        dsimp only [P_mod]; ring
      have heqQ : (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀)
            (T_base_Z j + ∑ t : I_tri, Test.tap ⟨Cut.full I₀, z_prime t.1 t.2.1 t.2.2, hz_prime_typed t.1 t.2.1 t.2.2, M_mid⟩ ((l : ℝ) ^ 200)) =
          (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀)
            (T_base_Z j + ∑ i : Fin (k + r), ∑ α : Rest, ∑ d : Fin pr.a.q,
              Test.tap ⟨Cut.full I₀, z_prime i α d, hz_prime_typed i α d, M_mid⟩ ((l : ℝ) ^ 200)) :=
        congrArg (fun T => (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z j + T)) htapQ_eq
      have heqF : (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀)
            (T_base_Z j + ∑ t : I_tri, Test.tap ⟨Cut.full I₀, z_prime t.1 t.2.1 t.2.2, hz_prime_typed t.1 t.2.1 t.2.2, P_mod (j + a₀)⟩ ((l : ℝ) ^ 200)) =
          (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z (j + a₀)) :=
        (congrArg (fun T => (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z j + T)) htapF_eq).trans hnet_F
      let vQ : ℝ := (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀)
        (T_base_Z j + ∑ i : Fin (k + r), ∑ α : Rest, ∑ d : Fin pr.a.q,
          Test.tap ⟨Cut.full I₀, z_prime i α d, hz_prime_typed i α d, M_mid⟩ ((l : ℝ) ^ 200))
      let vF : ℝ := (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z (j + a₀))
      let v0 : ℝ := (TwoBand.Calibration.Period.background rb_Z.C 1).net (P.W v κ₀) (T_base_Z j)
      let sQ : ℝ := ∑ t : I_tri, (Cut.full I₀).J.mass * ((l : ℝ) ^ 200 - d_α t.2.1) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (M_mid : ℝ) - Real.log (P_mod j : ℝ)))
      let sF : ℝ := ∑ t : I_tri, (Cut.full I₀).J.mass * ((l : ℝ) ^ 200 - d_α t.2.1) *
        ((Module.finrank ℚ K : ℝ) * (Real.log (P_mod (j + a₀) : ℝ) - Real.log (P_mod j : ℝ)))
      have hsh1 : 0 ≤ sQ - (vQ - v0) := by
        have h := hsh.1; dsimp only at h; rwa [heqQ] at h
      have hsh2 : sQ - (vQ - v0) ≤ sF - (vF - v0) := by
        have h := hsh.2; dsimp only at h; rwa [heqQ, heqF] at h
      have h1 : 0 ≤ sQ / denom - (vQ - v0) / denom := by
        rw [← sub_div]; exact div_nonneg hsh1 hdenom_pos.le
      have h2 : sQ / denom - (vQ - v0) / denom ≤ sF / denom - (vF - v0) / denom := by
        rw [← sub_div, ← sub_div]; exact div_le_div_of_nonneg_right hsh2 hdenom_pos.le
      rw [hℓ_eq M_mid hMm_pos] at h1 h2
      rw [hℓ_eq (P_mod (j + a₀)) (pow_pos hD_prod_pos _)] at h2
      exact ⟨h1, h2⟩
  }, le_rfl⟩

end MainTheorems

section ExportedTheorems

/-- **Theorem C (`thm:C`, `spectral-main.tex` §§7.1, 7.4–7.6)**:
for any Galois number field `K / ℚ` carrying `ChebotarevResult K`, any `WindowPrice.System K`,
any `GateTree`, any slot family with same-label disjoint bands, and any integral row matrix `L_row`
satisfying `IndepOnOrder` on every slot, and ANY tolerances `slack > 0`, `ε_err > 0`, for all
sufficiently large `l : ℕ` there exists a complete calibrated packet system `CalibratedSystem`
at scale `G = (l : ℝ)` with error `sys.err ≤ ε_err`! -/
theorem thm_C (K : Type) [Field K] [NumberField K] [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K]
    (hCheb : ChebotarevResult K) (P : WindowPrice.System K)
    (tree : GateTree) (k r : ℕ) [NeZero (k + r)]
    {ι_s : Type*} [Fintype ι_s] (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (L_row : Fin k → Fin r → 𝓞 K)
    (hind : ∀ u : ι_s, IndepOnOrder L_row (slots u).order)
    (S_P : Finset Nat.Primes) {h_star : ℝ} (hh_star : 0 < h_star) (a_max : ℕ)
    {slack ε_err : ℝ} (hslack : 0 < slack) (hε_err : 0 < ε_err) :
    ∀ᶠ l : ℕ in atTop,
      ∃ sys : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max (l : ℝ),
        sys.err ≤ ε_err := by
  have hev_pr := exists_thmCParams K hCheb tree k r slots hdisj L_row S_P hh_star hslack hε_err a_max
  have hev_sub : ∀ᶠ l : ℕ in atTop,
      ((tree.numLeaves : ℝ) * (l : ℝ) ^ 2 + ∑ i : Fin k, rowWeight slots i) /
        (Module.finrank ℚ K : ℝ) ≤ (l : ℝ) ^ 3 := by
    let C_rw : ℝ := max 0 (∑ i : Fin k, rowWeight slots i)
    have h1 : ∀ᶠ l : ℕ in atTop,
        ((tree.numLeaves : ℝ) + C_rw) / (Module.finrank ℚ K : ℝ) ≤ (l : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [eventually_ge_atTop 1, h1] with l hl hge
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have he_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have hsq1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
    have hnum : (tree.numLeaves : ℝ) * (l : ℝ) ^ 2 + ∑ i : Fin k, rowWeight slots i ≤
        ((tree.numLeaves : ℝ) + C_rw) * (l : ℝ) ^ 2 := by
      have hcrw : ∑ i : Fin k, rowWeight slots i ≤ C_rw * (l : ℝ) ^ 2 :=
        (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left 0 _) hsq1)
      linarith only [hcrw]
    calc ((tree.numLeaves : ℝ) * (l : ℝ) ^ 2 + ∑ i : Fin k, rowWeight slots i) / (Module.finrank ℚ K : ℝ)
        ≤ (((tree.numLeaves : ℝ) + C_rw) * (l : ℝ) ^ 2) / (Module.finrank ℚ K : ℝ) :=
          div_le_div_of_nonneg_right hnum he_pos.le
      _ = (((tree.numLeaves : ℝ) + C_rw) / (Module.finrank ℚ K : ℝ)) * (l : ℝ) ^ 2 := by ring
      _ ≤ (l : ℝ) * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hge (by positivity)
      _ = (l : ℝ) ^ 3 := by ring
  filter_upwards [hev_pr, hev_sub] with l ⟨pr⟩ hsub
  exact thmC_build_system pr hdisj hind hh_star hε_err hsub P

/-- Unconditional specialization of **Theorem C** to any prime-cyclotomic join `K = K₀(ζ_M)` over
a rational-Galois subfield `K₀ / ℚ` unramified at `M` (in particular `EM k M = E0 k (ζ_M)`). -/
theorem thm_C_cyclotomic (K : Type) [Field K] [NumberField K] [Profiles] [Bose] [Degree.SegreTheory]
    [IsGalois ℚ K] (K₀ : IntermediateField ℚ K) [IsGalois ℚ K₀]
    (hK₀ : IsRationalGroup Gal(K₀/ℚ))
    {M : ℕ} (hM : M.Prime) (h_unram : ¬ (M : ℤ) ∣ NumberField.discr K₀)
    {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    (hjoin : K₀ ⊔ IntermediateField.adjoin ℚ ({ζ} : Set K) = ⊤)
    (P : WindowPrice.System K)
    (tree : GateTree) (k r : ℕ) [NeZero (k + r)]
    {ι_s : Type*} [Fintype ι_s] (slots : ι_s → MarkingSlot K tree k)
    (hdisj : ∀ u₁ u₂ : ι_s, u₁ ≠ u₂ → (slots u₁).g = (slots u₂).g →
      Disjoint ((slots u₁).band : Set ℝ) ((slots u₂).band : Set ℝ))
    (L_row : Fin k → Fin r → 𝓞 K)
    (hind : ∀ u : ι_s, IndepOnOrder L_row (slots u).order)
    (S_P : Finset Nat.Primes) {h_star : ℝ} (hh_star : 0 < h_star) (a_max : ℕ)
    {slack ε_err : ℝ} (hslack : 0 < slack) (hε_err : 0 < ε_err) :
    ∀ᶠ l : ℕ in atTop,
      ∃ sys : CalibratedSystem K P tree k r slots L_row S_P h_star slack a_max (l : ℝ),
        sys.err ≤ ε_err :=
  thm_C K (chebotarev_of_cyclotomic_join K K₀ hK₀ hM h_unram hζ hjoin)
    P tree k r slots hdisj L_row hind S_P hh_star a_max hslack hε_err

end ExportedTheorems

end TwoBand.Calibration.TheoremC
