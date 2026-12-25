import TwoBand.Calibration.TreeShadow
import TwoBand.Volume.FrameRealization
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# M3.5 · Woodbury / Schur-Complement Graph Metric & Cold-Cost Predictor Bridge (§§8.4–8.5)

Establishes the exact finite-dimensional linear-algebra identities connecting the calibration
predictor `TwoBand.Calibration.predictor` / `gammaJ` / `gsDist` (`TreeShadow.lean`) to the
graph column metric `frameGraphMatrix` and `frameLogGram` (`FrameRealization.lean`):

1. **Woodbury identity (`woodbury_graph_inv`)**:
   `(1 + (D⁻¹ L)ᴴ (D⁻¹ L))⁻¹ = 1 - Lᴴ (D² + L Lᴴ)⁻¹ L` for positive diagonal `D = diag(s)`.
2. **Gram–Schmidt prefix determinant (`prefix_gram_det_eq_prod_gsDist_sq`)**:
   for any `m ≤ n`, the `m × m` leading Gram determinant of `M * diag(S)` equals
   `∏_{i < m} gsDist M S i ^ 2`.
3. **Exact Schur-complement log-volume (`sum_log_gsDist_diffForm_eq_frameLogGram`)**:
   for the difference-form block matrix `M_full = [[1, -L], [0, F]]` with diagonal scales
   `S_full = (s, 1)`, every suffix prefix `0 ≤ m ≤ r` satisfies the exact identity
   `∑_{j < m} log (gsDist M_full S_full (k + j)) = frameLogGram G_graph F_m`.
4. **Embedding-summed `gammaJ` quotient identity (`sum_gammaJ_diffForm_interval_eq_logVolume`)**:
   for any `m₁ ≤ m₂ ≤ r`, summing `gammaJ` over `[k + m₁, k + m₂)` equals
   `[E : ℚ] * (avg_σ frameLogGram G_graph F_{m₂} - avg_σ frameLogGram G_graph F_{m₁})`.
5. **Augmented packet stack (`augmented_graph_matrix_eq_frameGraphMatrix`)**:
   stacking the `k_p` marked packet rows `a_i * rows_i` (weights `B_pkt`), `r` zero-order
   residual rows `A` (weight `0`), and `r` zero-order identity rows `1` (weight `0`) reproduces
   `frameGraphMatrix σ (fun i => B_pkt i / [E : ℚ]) rows a A` identically.
6. **Exact predictor differences for `eq:Dprice` (`predictor_diff_price_eq`) and `eq:D5cold`
   (`predictor_diff_flag_eq`)**.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real NumberField Matrix
open TwoBand.Calibration
open scoped BigOperators Classical ComplexConjugate ComplexOrder

/-! ## Section 1 · Woodbury Identity and Leading Gram–Schmidt Determinants -/

section WoodburyGS

private lemma mat_inv_decEq {ι : Type*} [Fintype ι] {d1 d2 : DecidableEq ι}
    (M : Matrix ι ι ℂ) :
    @Inv.inv _ (@Matrix.inv ι ℂ _ d1 _) M = @Inv.inv _ (@Matrix.inv ι ℂ _ d2 _) M := by
  have : d1 = d2 := Subsingleton.elim d1 d2
  subst this; rfl

private lemma mat_det_decEq {ι : Type*} [Fintype ι] {d1 d2 : DecidableEq ι}
    (M : Matrix ι ι ℂ) :
    @Matrix.det ι d1 _ _ _ M = @Matrix.det ι d2 _ _ _ M := by
  have : d1 = d2 := Subsingleton.elim d1 d2
  subst this; rfl

private lemma frameLogGram_eq_of_det_c {I ι : Type*} [Fintype I] [Fintype ι]
    [DecidableEq I] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (P : Matrix I ι ℂ) (z : ℂ)
    (h : (P * G⁻¹ * Pᴴ).det = z) :
    frameLogGram G P = Real.log ‖z‖ / 2 := by
  unfold frameLogGram
  rw [mat_inv_decEq (d1 := Classical.decEq ι) (d2 := ‹DecidableEq ι›) G,
    mat_det_decEq (d1 := Classical.decEq I) (d2 := ‹DecidableEq I›) _, h]

private lemma diag_sq_posDef {k : ℕ} (s : Fin k → ℝ) (hs : ∀ i, 0 < s i) :
    (Matrix.diagonal (fun i : Fin k => ((s i ^ 2 : ℝ) : ℂ))).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro i
  exact_mod_cast sq_pos_of_pos (hs i)

/-- Positive definiteness of `H = diag(s^2) + L * Lᴴ`. -/
lemma graphH_posDef {k r : ℕ} (L : Matrix (Fin k) (Fin r) ℂ) (s : Fin k → ℝ)
    (hs : ∀ i, 0 < s i) :
    (Matrix.diagonal (fun i : Fin k => ((s i ^ 2 : ℝ) : ℂ)) + L * Lᴴ).PosDef := by
  have hps : (L * Lᴴ).PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Lᴴ
  exact (diag_sq_posDef s hs).add_posSemidef hps

/-- Positive definiteness of the dual graph metric `G = 1 + (D⁻¹ L)ᴴ (D⁻¹ L)`. -/
lemma graphG_posDef {k r : ℕ} (L : Matrix (Fin k) (Fin r) ℂ) (s : Fin k → ℝ) :
    let Dinv : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => ((s i)⁻¹ : ℂ))
    ((1 : Matrix (Fin r) (Fin r) ℂ) + (Dinv * L)ᴴ * (Dinv * L)).PosDef :=
  Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)

/-- **Woodbury matrix inverse identity:**
for `s i > 0`, `H = diag(s^2) + L * Lᴴ`, and `G = 1 + (diag(s⁻¹) * L)ᴴ * (diag(s⁻¹) * L)`,
we have `G⁻¹ = 1 - Lᴴ * H⁻¹ * L`! -/
theorem woodbury_graph_inv {k r : ℕ} (L : Matrix (Fin k) (Fin r) ℂ) (s : Fin k → ℝ)
    (hs : ∀ i, 0 < s i) :
    let D2 : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ))
    let Dinv : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => ((s i)⁻¹ : ℂ))
    let H : Matrix (Fin k) (Fin k) ℂ := D2 + L * Lᴴ
    let G : Matrix (Fin r) (Fin r) ℂ := 1 + (Dinv * L)ᴴ * (Dinv * L)
    G⁻¹ = 1 - Lᴴ * H⁻¹ * L := by
  intro D2 Dinv H G
  have hH_unit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp (graphH_posDef L s hs).isUnit
  have hH_mul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_unit
  have hDinv_H : Dinvᴴ = Dinv := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Dinv, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, star_zero]
  have hDinv2 : Dinv * Dinv = Matrix.diagonal (fun i : Fin k => (((s i ^ 2)⁻¹ : ℝ) : ℂ)) := by
    ext i j
    simp only [Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with hij
    · push_cast; rw [sq, mul_inv]
    · rfl
  have hDinv2_D2 : (Dinv * Dinv) * D2 = 1 := by
    rw [hDinv2]
    ext i j
    simp only [D2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · have hne : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs i).ne'
      push_cast
      field_simp [hne]
    · rfl
  have hG_eq : G = 1 + Lᴴ * (Dinv * Dinv) * L := by
    dsimp only [G]
    rw [Matrix.conjTranspose_mul, hDinv_H]
    simp only [Matrix.mul_assoc]
  have hmul : G * (1 - Lᴴ * H⁻¹ * L) = 1 := by
    rw [hG_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul]
    have hfactor : Lᴴ * H⁻¹ * L + Lᴴ * (Dinv * Dinv) * L * (Lᴴ * H⁻¹ * L) =
        Lᴴ * (Dinv * Dinv) * H * H⁻¹ * L := by
      have hH_def : Dinv * Dinv * H = 1 + Dinv * Dinv * (L * Lᴴ) := by
        dsimp only [H]
        rw [Matrix.mul_add, hDinv2_D2]
      calc Lᴴ * H⁻¹ * L + Lᴴ * (Dinv * Dinv) * L * (Lᴴ * H⁻¹ * L)
          = Lᴴ * ((1 + (Dinv * Dinv) * (L * Lᴴ)) * H⁻¹ * L) := by
            simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc]
        _ = Lᴴ * ((Dinv * Dinv * H) * H⁻¹ * L) := by rw [← hH_def]
        _ = Lᴴ * (Dinv * Dinv) * H * H⁻¹ * L := by simp only [Matrix.mul_assoc]
    have hcancel : Lᴴ * (Dinv * Dinv) * H * H⁻¹ * L = Lᴴ * (Dinv * Dinv) * L := by
      calc Lᴴ * (Dinv * Dinv) * H * H⁻¹ * L
          = Lᴴ * (Dinv * Dinv) * (H * H⁻¹) * L := by simp only [Matrix.mul_assoc]
        _ = Lᴴ * (Dinv * Dinv) * L := by rw [hH_mul, Matrix.mul_one]
    rw [hfactor, hcancel]
    abel
  exact Matrix.inv_eq_right_inv hmul

/-- **Leading `m × m` Gram determinant equals product of squared Gram–Schmidt distances:**
for any `m ≤ n`, `M : Matrix (Fin n) (Fin n) ℂ`, and `S : Fin n → ℝ`, letting `A_m` be the
first `m` rows of `M * diag(S)`, we have
`(A_m * A_mᴴ).det = ∏ i : Fin m, (gsDist M S ⟨i.val, ...⟩ ^ 2 : ℂ)`. -/
theorem prefix_gram_det_eq_prod_gsDist_sq {n m : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) (S : Fin n → ℝ) :
    let A_m : Matrix (Fin m) (Fin n) ℂ :=
      Matrix.of fun i l => M ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ l * (S l : ℂ)
    (A_m * A_mᴴ).det =
      ∏ i : Fin m, ((gsDist M S ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ ^ 2 : ℝ) : ℂ) := by
  intro A_m
  let emb (i : Fin m) : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩
  let U_m : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i l => gsVec M S (emb i) l
  -- For each `j : Fin m`, express `starProjection` onto `prevRowSpan M S (emb j)` using rows `< j`.
  have hproj (j : Fin m) :
      ∃ c : Fin m → ℂ, (∀ i, j ≤ i → c i = 0) ∧
        (prevRowSpan M S (emb j)).starProjection (scaledRow M S (emb j)) =
          ∑ i : Fin m, c i • scaledRow M S (emb i) := by
    have hmem : (prevRowSpan M S (emb j)).starProjection (scaledRow M S (emb j)) ∈
        Submodule.span ℂ (Set.range fun i : {i : Fin n // i < emb j} => scaledRow M S i.1) := by
      have h0 := Submodule.starProjection_apply_mem (prevRowSpan M S (emb j)) (scaledRow M S (emb j))
      change _ ∈ Submodule.span ℂ ((fun i : {i : Fin n // i < emb j} => scaledRow M S i.1) '' Set.univ)
        at h0
      rwa [Set.image_univ] at h0
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨f, hf⟩ := hmem
    refine ⟨fun i => if h : i < j then f ⟨emb i, h⟩ else 0,
      fun i hi => dite_eq_right (not_lt.mpr hi), ?_⟩
    rw [← hf]
    have hsub : (∑ i : Fin m, (if h : i < j then f ⟨emb i, h⟩ else 0) • scaledRow M S (emb i)) =
        ∑ i ∈ Finset.univ.filter (· < j),
          (if h : i < j then f ⟨emb i, h⟩ else 0) • scaledRow M S (emb i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hsub]
    refine Finset.sum_bij (fun (x : {i : Fin n // i < emb j}) _ =>
        (⟨x.1.val, Nat.lt_trans x.2 j.isLt⟩ : Fin m))
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun a _ b _ h => Subtype.ext (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)))
      (fun i hi => ⟨⟨emb i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun x _ => by
        have hxlt : (⟨x.1.val, Nat.lt_trans x.2 j.isLt⟩ : Fin m) < j := x.2
        rw [dite_eq_left hxlt])
  choose c hc_zero hc_eq using hproj
  let L_m : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j i => if j = i then 1 else -c j i
  have hL_tri : L_m.IsLowerTriangular := fun j i hji => by
    have hlt : j < i := hji
    simp [L_m, ne_of_lt hlt, hc_zero j i (le_of_lt hlt)]
  have hL_det : L_m.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L_m hL_tri]
    exact Finset.prod_eq_one fun j _ => by simp [L_m]
  have hU_eq : U_m = L_m * A_m := by
    ext j l
    simp only [U_m, L_m, A_m, Matrix.mul_apply, Matrix.of_apply]
    have hgs : gsVec M S (emb j) l = scaledRow M S (emb j) l -
        ∑ i : Fin m, c j i * scaledRow M S (emb i) l := by
      unfold gsVec
      rw [hc_eq j]
      simp [Finset.sum_apply]
    rw [hgs, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    have hsplit : ∑ i : Fin m, (if j = i then (1 : ℂ) else -c j i) * (M (emb i) l * (S l : ℂ)) =
        (M (emb j) l * (S l : ℂ)) +
        ∑ i ∈ Finset.univ.erase j, (-c j i) * (M (emb i) l * (S l : ℂ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_right (Finset.mem_erase.mp hi).1.symm]
    rw [hsplit]
    have hcj : c j j = 0 := hc_zero j j le_rfl
    have hsum' : ∑ i : Fin m, -(c j i * scaledRow M S (emb i) l) =
        ∑ i ∈ Finset.univ.erase j, (-c j i) * (M (emb i) l * (S l : ℂ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hcj, zero_mul, neg_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => by simp [scaledRow]
    rw [hsum']
    rfl
  have hUUh : U_m * U_mᴴ =
      Matrix.diagonal (fun i : Fin m => ((gsDist M S (emb i) ^ 2 : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_m, Matrix.of_apply,
      Matrix.diagonal_apply]
    have hinner : ∑ l : Fin n, gsVec M S (emb i) l * star (gsVec M S (emb j) l) =
        inner ℂ (gsVec M S (emb j)) (gsVec M S (emb i)) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun l _ => by simp [RCLike.inner_apply]
    rw [hinner]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K]
      simp [gsDist]
    · have hemb_ne : emb j ≠ emb i := fun h => hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h.symm))
      rw [ite_eq_right hij, gsVec_inner_eq_zero M S hemb_ne]
  have hdet_U : (U_m * U_mᴴ).det = (A_m * A_mᴴ).det := by
    rw [hU_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A_m A_mᴴ L_mᴴ,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hL_det]
    simp
  rw [← hdet_U, hUUh, Matrix.det_diagonal]

end WoodburyGS

/-! ## Section 2 · Exact Schur-Complement Graph Log-Volume Identity -/

section SchurGraphLogVolume

/-- **Exact embeddingwise Schur-complement identity (`spectral-main.tex` §8.4 `eq:Dgraph`):**
for `M_full = [[1_k, -L], [0, F]]` with diagonal scales `S_full = (s, 1)` (`s i > 0`, `F.det ≠ 0`)
and dual graph metric `G = 1 + (diag(s⁻¹) L)ᴴ (diag(s⁻¹) L)`, for EVERY prefix length `m ≤ r`,
`∑_{j < m} log (gsDist M_full S_full (k + j)) = frameLogGram G F_m`! -/
theorem sum_log_gsDist_diffForm_eq_frameLogGram {k r m : ℕ} (hm : m ≤ r)
    (L : Matrix (Fin k) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) (hF : F.det ≠ 0)
    (s : Fin k → ℝ) (hs : ∀ i, 0 < s i) :
    let M_full : Matrix (Fin (k + r)) (Fin (k + r)) ℂ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L) 0 F)
    let S_full : Fin (k + r) → ℝ := fun j =>
      match finSumFinEquiv.symm j with | .inl i => s i | .inr _ => 1
    let Dinv : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => ((s i)⁻¹ : ℂ))
    let G : Matrix (Fin r) (Fin r) ℂ := 1 + (Dinv * L)ᴴ * (Dinv * L)
    let F_m : Matrix (Fin m) (Fin r) ℂ :=
      Matrix.of fun i j => F ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ j
    ∑ j : Fin m, Real.log (gsDist M_full S_full (Fin.natAdd k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)) =
      frameLogGram G F_m := by
  intro M_full S_full Dinv G F_m
  let D2 : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ))
  let H : Matrix (Fin k) (Fin k) ℂ := D2 + L * Lᴴ
  have hH_pos : H.PosDef := graphH_posDef L s hs
  have hH_unit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pos.isUnit
  have hM_det : M_full.det ≠ 0 := by
    dsimp only [M_full]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact hF
  have hS_pos : ∀ j : Fin (k + r), 0 < S_full j := fun j => by
    dsimp only [S_full]
    cases finSumFinEquiv.symm j with
    | inl i => exact hs i
    | inr _ => exact zero_lt_one
  let idxKM (i : Fin (k + m)) : Fin (k + r) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_left hm k)⟩
  let idxK (i : Fin k) : Fin (k + r) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k r)⟩
  let A_km : Matrix (Fin (k + m)) (Fin (k + r)) ℂ :=
    Matrix.of fun i l => M_full (idxKM i) l * (S_full l : ℂ)
  let A_k : Matrix (Fin k) (Fin (k + r)) ℂ :=
    Matrix.of fun i l => M_full (idxK i) l * (S_full l : ℂ)
  let eR : Fin k ⊕ Fin r ≃ Fin (k + r) := finSumFinEquiv
  have hidx_l (a : Fin k) : idxKM (finSumFinEquiv (Sum.inl a)) = eR (Sum.inl a) := Fin.ext rfl
  have hidx_r (a : Fin m) :
      idxKM (finSumFinEquiv (Sum.inr a)) = eR (Sum.inr ⟨a.val, Nat.lt_of_lt_of_le a.isLt hm⟩) :=
    Fin.ext (by simp [idxKM, eR, finSumFinEquiv_apply_right])
  have hM_ll (a b : Fin k) : M_full (eR (Sum.inl a)) (eR (Sum.inl b)) = if a = b then 1 else 0 := by
    dsimp only [M_full, eR]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
  have hM_lr (a : Fin k) (b : Fin r) : M_full (eR (Sum.inl a)) (eR (Sum.inr b)) = -L a b := by
    dsimp only [M_full, eR]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]
  have hM_rl (a : Fin r) (b : Fin k) : M_full (eR (Sum.inr a)) (eR (Sum.inl b)) = 0 := by
    dsimp only [M_full, eR]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  have hM_rr (a b : Fin r) : M_full (eR (Sum.inr a)) (eR (Sum.inr b)) = F a b := by
    dsimp only [M_full, eR]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]
  have hS_l (l : Fin k) : S_full (eR (Sum.inl l)) = s l := by
    dsimp only [S_full, eR]; rw [Equiv.symm_apply_apply]
  have hS_r (l : Fin r) : S_full (eR (Sum.inr l)) = 1 := by
    dsimp only [S_full, eR]; rw [Equiv.symm_apply_apply]
  have hA_km_blocks : (A_km * A_kmᴴ).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks H (-L * F_mᴴ) (-F_m * Lᴴ) (F_m * F_mᴴ) := by
    ext (i₁ | i₂) (j₁ | j₂)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply,
        Matrix.conjTranspose_apply, A_km, Matrix.of_apply, hidx_l]
      rw [← Equiv.sum_comp eR, Fintype.sum_sum_type]
      simp_rw [hM_ll, hM_lr, hS_l, hS_r]
      have hD2_eq : (∑ l : Fin k,
          (if i₁ = l then (1 : ℂ) else 0) * (s l : ℂ) *
            star ((if j₁ = l then (1 : ℂ) else 0) * (s l : ℂ))) = D2 i₁ j₁ := by
        by_cases hij : i₁ = j₁
        · subst hij
          rw [Finset.sum_eq_single i₁]
          · simp [D2, sq]
          · intro l _ hl; simp [hl.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [D2, Matrix.diagonal_apply, hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases h1 : i₁ = l
          · subst h1; simp [Ne.symm hij]
          · simp [h1]
      rw [hD2_eq]
      simp [H, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply,
        Matrix.conjTranspose_apply, A_km, Matrix.of_apply, hidx_l, hidx_r]
      rw [← Equiv.sum_comp eR, Fintype.sum_sum_type]
      simp_rw [hM_ll, hM_lr, hM_rl, hM_rr, hS_l, hS_r]
      simp [F_m]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply,
        Matrix.conjTranspose_apply, A_km, Matrix.of_apply, hidx_l, hidx_r]
      rw [← Equiv.sum_comp eR, Fintype.sum_sum_type]
      simp_rw [hM_ll, hM_lr, hM_rl, hM_rr, hS_l, hS_r]
      simp [F_m]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
        Matrix.conjTranspose_apply, A_km, Matrix.of_apply, hidx_r]
      rw [← Equiv.sum_comp eR, Fintype.sum_sum_type]
      simp_rw [hM_rl, hM_rr, hS_l, hS_r]
      simp [F_m]
  have hA_k_eq : A_k * A_kᴴ = H := by
    ext i₁ j₁
    have h11 := congrFun (congrFun hA_km_blocks (Sum.inl i₁)) (Sum.inl j₁)
    simpa [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply,
      Matrix.conjTranspose_apply, A_km, A_k, idxKM, idxK, finSumFinEquiv_apply_left] using h11
  have hschur_mat :
      F_m * F_mᴴ - (-F_m * Lᴴ) * H⁻¹ * (-L * F_mᴴ) = F_m * G⁻¹ * F_mᴴ := by
    rw [woodbury_graph_inv L s hs, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rfl
  have hdet_km : (A_km * A_kmᴴ).det = H.det * (F_m * G⁻¹ * F_mᴴ).det := by
    let _ : Invertible H := H.invertibleOfIsUnitDet hH_unit
    have hre := Matrix.det_reindex_self finSumFinEquiv.symm (A_km * A_kmᴴ)
    change ((A_km * A_kmᴴ).submatrix finSumFinEquiv finSumFinEquiv).det = (A_km * A_kmᴴ).det at hre
    rw [← hre, hA_km_blocks, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hschur_mat]
  -- Now equate with `prefix_gram_det_eq_prod_gsDist_sq` at `k + m` and `k`!
  have hgs_km := prefix_gram_det_eq_prod_gsDist_sq (Nat.add_le_add_left hm k) M_full S_full
  have hgs_k := prefix_gram_det_eq_prod_gsDist_sq (Nat.le_add_right k r) M_full S_full
  change (A_km * A_kmᴴ).det = _ at hgs_km
  change (A_k * A_kᴴ).det = _ at hgs_k
  rw [hA_k_eq] at hgs_k
  have hprod_split :
      (∏ i : Fin (k + m), ((gsDist M_full S_full ⟨i.val, by omega⟩ ^ 2 : ℝ) : ℂ)) =
      (∏ i : Fin k, ((gsDist M_full S_full ⟨i.val, by omega⟩ ^ 2 : ℝ) : ℂ)) *
      (∏ j : Fin m, ((gsDist M_full S_full (Fin.natAdd k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) ^ 2 : ℝ) : ℂ)) := by
    rw [Fin.prod_univ_add]
    rfl
  rw [hprod_split, ← hgs_k, hdet_km] at hgs_km
  have hH_det_ne : H.det ≠ 0 := hH_pos.det_pos.ne'
  have hFG_det : (F_m * G⁻¹ * F_mᴴ).det =
      ∏ j : Fin m, ((gsDist M_full S_full (Fin.natAdd k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) ^ 2 : ℝ) : ℂ) :=
    mul_left_cancel₀ hH_det_ne hgs_km
  rw [frameLogGram_eq_of_det_c G F_m _ hFG_det]
  have hpos_j : ∀ j : Fin m,
      0 < gsDist M_full S_full (Fin.natAdd k ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) :=
    fun j => gsDist_pos_of_det_ne_zero hM_det hS_pos _
  rw [norm_prod, Real.log_prod (fun j _ => by
    simp only [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_pos_of_pos (hpos_j j)).ne')]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.log_pow, Nat.cast_ofNat]
  ring

/-- **Embedding-summed `gammaJ` interval identity (`eq:Dprice` / `eq:D5cold` core):**
for integral `L_int : Matrix (Fin k) (Fin r) (𝓞 E)` and unimodular/invertible
`F_int : Matrix (Fin r) (Fin r) (𝓞 E)` (`F_int.det ≠ 0`), on any range `[m₁, m₁ + d)` (`m₁ + d ≤ r`),
`∑_{j < d} gammaJ M₀ (scaleX E B) (k + m₁ + j) = [E : ℚ] * (avg_σ frameLogGram G_σ F_{m₁+d, σ} - avg_σ frameLogGram G_σ F_{m₁, σ})`! -/
theorem sum_gammaJ_diffForm_interval_eq_logVolume
    {E : Type} [Field E] [NumberField E] {k r m₁ d : ℕ} (hm : m₁ + d ≤ r)
    (L_int : Matrix (Fin k) (Fin r) (𝓞 E))
    (F_int : Matrix (Fin r) (Fin r) (𝓞 E)) (hF : F_int.det ≠ 0)
    (B : Fin k → ℝ) :
    let M₀ : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 E) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_int) 0 F_int)
    let G_of (σ : E →+* ℂ) : Matrix (Fin r) (Fin r) ℂ :=
      let Dinv : Matrix (Fin k) (Fin k) ℂ :=
        Matrix.diagonal (fun i => ((Real.exp (B i / Module.finrank ℚ E))⁻¹ : ℂ))
      let Lσ : Matrix (Fin k) (Fin r) ℂ := L_int.map fun a => σ (a : E)
      1 + (Dinv * Lσ)ᴴ * (Dinv * Lσ)
    let F_pref (m : ℕ) (hml : m ≤ r) (σ : E →+* ℂ) : Matrix (Fin m) (Fin r) ℂ :=
      Matrix.of fun i j => σ (F_int ⟨i.val, Nat.lt_of_lt_of_le i.isLt hml⟩ j : E)
    ∑ j : Fin d, gammaJ M₀ (scaleX E B)
        (Fin.natAdd k ⟨m₁ + j.val, by omega⟩) =
      ∑ σ : E →+* ℂ,
        (frameLogGram (G_of σ) (F_pref (m₁ + d) hm σ) -
         frameLogGram (G_of σ) (F_pref m₁ (Nat.le_trans (Nat.le_add_right m₁ d) hm) σ)) := by
  intro M₀ G_of F_pref
  unfold gammaJ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let s : Fin k → ℝ := fun i => Real.exp (B i / Module.finrank ℚ E)
  have hs : ∀ i, 0 < s i := fun i => Real.exp_pos _
  let Lσ : Matrix (Fin k) (Fin r) ℂ := L_int.map fun a => σ (a : E)
  let Fσ : Matrix (Fin r) (Fin r) ℂ := F_int.map fun a => σ (a : E)
  have hFσ : Fσ.det ≠ 0 := by
    change (RingHom.mapMatrix (σ.comp (algebraMap (𝓞 E) E)) F_int).det ≠ 0
    rw [← RingHom.map_det]
    intro h0
    have hinj := σ.injective.comp (IsFractionRing.injective (𝓞 E) E)
    exact hF (hinj (by simpa using h0))
  have hM_map : M₀.map (fun a => σ (a : E)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-Lσ) 0 Fσ) := by
    ext i j
    dsimp only [M₀, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;>
      simp [Lσ, Fσ, Matrix.one_apply]
  have hS_eq : scaleX E B = fun j : Fin (k + r) =>
      match finSumFinEquiv.symm j with | Sum.inl i => s i | Sum.inr _ => 1 := rfl
  have h2 := sum_log_gsDist_diffForm_eq_frameLogGram hm Lσ Fσ hFσ s hs
  have h1 := sum_log_gsDist_diffForm_eq_frameLogGram (Nat.le_trans (Nat.le_add_right m₁ d) hm)
    Lσ Fσ hFσ s hs
  rw [← hM_map, ← hS_eq] at h1 h2
  have hsplit :
      (∑ j : Fin (m₁ + d), Real.log (gsDist (M₀.map fun a => σ (a : E)) (scaleX E B)
          (Fin.natAdd k ⟨j.val, by omega⟩))) =
      (∑ j : Fin m₁, Real.log (gsDist (M₀.map fun a => σ (a : E)) (scaleX E B)
          (Fin.natAdd k ⟨j.val, by omega⟩))) +
      (∑ j : Fin d, Real.log (gsDist (M₀.map fun a => σ (a : E)) (scaleX E B)
          (Fin.natAdd k ⟨m₁ + j.val, by omega⟩))) := by
    rw [Fin.sum_univ_add]
    rfl
  dsimp only [G_of, F_pref] at *
  have h1' : (∑ j : Fin m₁, Real.log (gsDist (M₀.map fun a => σ (a : E)) (scaleX E B)
      (Fin.natAdd k ⟨j.val, by omega⟩))) =
      frameLogGram (G_of σ) (F_pref m₁ (Nat.le_trans (Nat.le_add_right m₁ d) hm) σ) := h1
  have h2' : (∑ j : Fin (m₁ + d), Real.log (gsDist (M₀.map fun a => σ (a : E)) (scaleX E B)
      (Fin.natAdd k ⟨j.val, by omega⟩))) =
      frameLogGram (G_of σ) (F_pref (m₁ + d) hm σ) := h2
  linarith [h1', h2', hsplit]

end SchurGraphLogVolume

/-! ## Section 3 · Augmented Packet Stack Matching `frameGraphMatrix` -/

section AugmentedStack

/-- Stack `k_p` marked packet rows `L_pkt`, `r` residual rows `A`, and `r` identity rows `1`
into a `(k_p + r + r) × r` integer matrix whose dual graph metric equals `frameGraphMatrix`. -/
def augmentedPacketMatrix {E : Type} [Field E] [NumberField E] {k_p r : ℕ}
    (L_pkt : Matrix (Fin k_p) (Fin r) (𝓞 E)) (A : Matrix (Fin r) (Fin r) (𝓞 E)) :
    Matrix (Fin (k_p + r + r)) (Fin r) (𝓞 E) :=
  Matrix.of fun i j =>
    Fin.addCases (motive := fun _ => 𝓞 E)
      (fun i₁ => Fin.addCases (motive := fun _ => 𝓞 E)
        (fun i_p => L_pkt i_p j)
        (fun i_a => A i_a j)
        i₁)
      (fun i_id => (1 : Matrix (Fin r) (Fin r) (𝓞 E)) i_id j)
      i

/-- Corresponding weight vector `[B_pkt; 0; 0]` on `Fin (k_p + r + r)`. -/
def augmentedWeights {k_p r : ℕ} (B_pkt : Fin k_p → ℝ) : Fin (k_p + r + r) → ℝ :=
  Fin.addCases (motive := fun _ => ℝ)
    (Fin.addCases (motive := fun _ => ℝ) B_pkt (fun _ => 0))
    (fun _ => 0)

/-- **Exact graph metric match:** the Woodbury graph metric `1 + (D⁻¹ L_tot)ᴴ (D⁻¹ L_tot)` of
`augmentedPacketMatrix L_pkt A` with weights `augmentedWeights B_pkt` equals
`frameGraphMatrix σ (fun i => B_pkt i / [E : ℚ]) rows a A` identically! -/
theorem augmented_graph_matrix_eq_frameGraphMatrix
    {E : Type} [Field E] [NumberField E] {k_p r : ℕ}
    (rows : Fin k_p → Fin r → E) (a : Fin k_p → 𝓞 E)
    (L_pkt : Matrix (Fin k_p) (Fin r) (𝓞 E))
    (hL_pkt : ∀ i j, (L_pkt i j : E) = (a i : E) * rows i j)
    (A : Matrix (Fin r) (Fin r) (𝓞 E)) (B_pkt : Fin k_p → ℝ) (σ : E →+* ℂ) :
    let Dinv : Matrix (Fin (k_p + r + r)) (Fin (k_p + r + r)) ℂ :=
      Matrix.diagonal (fun i => ((Real.exp (augmentedWeights (r := r) B_pkt i / Module.finrank ℚ E))⁻¹ : ℂ))
    let Lσ : Matrix (Fin (k_p + r + r)) (Fin r) ℂ :=
      (augmentedPacketMatrix L_pkt A).map fun x => σ (x : E)
    (1 : Matrix (Fin r) (Fin r) ℂ) + (Dinv * Lσ)ᴴ * (Dinv * Lσ) =
      frameGraphMatrix σ (fun i => B_pkt i / Module.finrank ℚ E) rows a A := by
  intro Dinv Lσ
  let M₁ : Matrix (Fin r) (Fin r) ℂ := (1 : Matrix (Fin r) (Fin r) ℂ) + (Dinv * Lσ)ᴴ * (Dinv * Lσ)
  let M₂ : Matrix (Fin r) (Fin r) ℂ :=
    frameGraphMatrix σ (fun i => B_pkt i / Module.finrank ℚ E) rows a A
  have hH₁ : M₁.IsHermitian := (graphG_posDef Lσ _).isHermitian
  have hH₂ : M₂.IsHermitian := (frameGraphMatrix_posDef σ _ rows a A).isHermitian
  have hquad : ∀ y : Fin r → ℂ, (star y ⬝ᵥ M₁ *ᵥ y).re = (star y ⬝ᵥ M₂ *ᵥ y).re := fun y => by
    rw [frameGraphMatrix_apply]
    dsimp only [M₁, frameGraphSq, framePacketSq]
    have h1 : (star y ⬝ᵥ (1 : Matrix (Fin r) (Fin r) ℂ) *ᵥ y).re = ∑ j : Fin r, ‖y j‖ ^ 2 := by
      simp only [Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : (star y ⬝ᵥ ((Dinv * Lσ)ᴴ * (Dinv * Lσ)) *ᵥ y).re =
        ∑ i : Fin (k_p + r + r), ‖((Dinv * Lσ) *ᵥ y) i‖ ^ 2 := by
      have hm : star y ⬝ᵥ ((Dinv * Lσ)ᴴ * (Dinv * Lσ)) *ᵥ y =
          star ((Dinv * Lσ) *ᵥ y) ⬝ᵥ ((Dinv * Lσ) *ᵥ y) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
          star_star]
      rw [hm]
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, h1, h2,
      Fin.sum_univ_add, Fin.sum_univ_add]
    have hp1 : (∑ i : Fin k_p, ‖((Dinv * Lσ) *ᵥ y) (Fin.castAdd r (Fin.castAdd r i))‖ ^ 2) =
        ∑ i : Fin k_p, Real.exp (-2 * (B_pkt i / Module.finrank ℚ E)) *
          ‖σ (a i : E) * frameRow σ (rows i) y‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have heval : ((Dinv * Lσ) *ᵥ y) (Fin.castAdd r (Fin.castAdd r i)) =
          ((Real.exp (-(B_pkt i / Module.finrank ℚ E)) : ℝ) : ℂ) *
            (σ (a i : E) * frameRow σ (rows i) y) := by
        simp only [Matrix.mulVec, dotProduct, Dinv, Lσ, Matrix.diagonal_mul, Matrix.map_apply,
          augmentedWeights, augmentedPacketMatrix, Matrix.of_apply, Fin.addCases_left,
          hL_pkt, frameRow, Real.exp_neg, Complex.ofReal_inv, map_mul, Finset.mul_sum, mul_assoc]
      rw [heval, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul]
      congr 1; ring_nf
    have hp2 : (∑ i : Fin r, ‖((Dinv * Lσ) *ᵥ y) (Fin.castAdd r (Fin.natAdd k_p i))‖ ^ 2) =
        ∑ i : Fin r, ‖∑ j : Fin r, σ (A i j : E) * y j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [Matrix.mulVec, dotProduct, Dinv, Lσ, Matrix.diagonal_mul, Matrix.map_apply,
        augmentedWeights, augmentedPacketMatrix, Matrix.of_apply, Fin.addCases_left,
        Fin.addCases_right, zero_div, Real.exp_zero, inv_one, Complex.ofReal_one, one_mul]
    have hp3 : (∑ i : Fin r, ‖((Dinv * Lσ) *ᵥ y) (Fin.natAdd (k_p + r) i)‖ ^ 2) =
        ∑ i : Fin r, ‖y i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [Matrix.mulVec, dotProduct, Dinv, Lσ, Matrix.diagonal_mul, Matrix.map_apply,
        augmentedWeights, augmentedPacketMatrix, Matrix.of_apply, Fin.addCases_right,
        zero_div, Real.exp_zero, inv_one, Complex.ofReal_one, one_mul, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hp1, hp2, hp3]
    ring
  have ht1 : Filter.Tendsto (fun _ : ℕ => M₁) Filter.atTop (nhds M₁) := tendsto_const_nhds
  have ht2 : Filter.Tendsto (fun _ : ℕ => M₁) Filter.atTop (nhds M₂) :=
    tendsto_hermitian_of_columns (fun _ => hH₁) hH₂ fun y => by
      simpa only [hquad y] using (tendsto_const_nhds (x := (star y ⬝ᵥ M₂ *ᵥ y).re))
  exact tendsto_nhds_unique ht1 ht2

end AugmentedStack

/-! ## Section 4 · Exact Predictor Differences (`eq:Dprice` & `eq:D5cold`) -/

section PredictorDifferences

variable {E : Type} [Field E] [NumberField E]

/-- **Exact `eq:Dprice` predictor difference:**
keeping the first `k` difference rows at common depth `U` and shifting coordinate rows `k + j`
from `h₀ j` to `h₀ j - δ j` yields
`predictor M₀ S bL h_shift - predictor M₀ S bL h_base = -∑ j, δ j * (bL + gammaJ M₀ S (k + j))`. -/
theorem predictor_diff_price_eq {k r : ℕ}
    (M₀ : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 E)) (S : Fin (k + r) → ℝ) (bL : ℝ)
    (U : Fin k → ℝ) (h₀ δ : Fin r → ℝ) :
    let h_base : Fin (k + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) U h₀
    let h_shift : Fin (k + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) U (fun j => h₀ j - δ j)
    predictor M₀ S bL h_shift - predictor M₀ S bL h_base =
      -∑ j : Fin r, δ j * (bL + gammaJ M₀ S (Fin.natAdd k j)) := by
  intro h_base h_shift
  unfold predictor
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hleft :
      (∑ i : Fin k, h_shift (Fin.castAdd r i) * (bL + gammaJ M₀ S (Fin.castAdd r i))) =
      ∑ i : Fin k, h_base (Fin.castAdd r i) * (bL + gammaJ M₀ S (Fin.castAdd r i)) :=
    Finset.sum_congr rfl fun i _ => by simp [h_shift, h_base]
  rw [hleft, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [h_shift, h_base, Fin.addCases_right]
  ring

/-- **Exact `eq:D5cold` predictor difference between flag matrix `F` and identity `1`:**
when `M_flag = [[1_k, -L], [0, F]]` and `M_id = [[1_k, -L], [0, 1_r]]` share the same
difference rows `(1_k, -L)` at depth `U`, and the coordinate increments `t_j + w_j` satisfy
`∑ j, w_j = 0`, the first `k` rows have IDENTICAL `gammaJ` (hence cancel!) and `bL` cancels
from the `w_j` sum, leaving:
`predictor M_flag S bL h_flag - predictor M_id S bL h_id = ∑ j, (t_j + w_j) * gammaJ M_flag S (k + j) - ∑ j, t_j * gammaJ M_id S (k + j)`! -/
theorem predictor_diff_flag_eq {k r : ℕ}
    (L_int : Matrix (Fin k) (Fin r) (𝓞 E))
    (F_int : Matrix (Fin r) (Fin r) (𝓞 E))
    (B : Fin k → ℝ) (bL : ℝ) (U : Fin k → ℝ) (t w : Fin r → ℝ)
    (hw_zero : ∑ j : Fin r, w j = 0) :
    let M_id : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 E) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_int) 0 1)
    let M_flag : Matrix (Fin (k + r)) (Fin (k + r)) (𝓞 E) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_int) 0 F_int)
    let h_id : Fin (k + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) U t
    let h_flag : Fin (k + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) U (fun j => t j + w j)
    predictor M_flag (scaleX E B) bL h_flag - predictor M_id (scaleX E B) bL h_id =
      (∑ j : Fin r, (t j + w j) * gammaJ M_flag (scaleX E B) (Fin.natAdd k j)) -
      (∑ j : Fin r, t j * gammaJ M_id (scaleX E B) (Fin.natAdd k j)) := by
  intro M_id M_flag h_id h_flag
  -- First `k` rows of `M_flag` and `M_id` are identical, so their `gsDist` and `gammaJ` agree!
  have hfirst_row : ∀ (σ : E →+* ℂ) (i : Fin k),
      scaledRow (M_flag.map fun a => σ (a : E)) (scaleX E B) (Fin.castAdd r i) =
      scaledRow (M_id.map fun a => σ (a : E)) (scaleX E B) (Fin.castAdd r i) := fun σ i => by
    ext l
    simp only [scaledRow, M_flag, M_id, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hci : finSumFinEquiv.symm (Fin.castAdd r i) = Sum.inl i := by
      rw [← finSumFinEquiv_apply_left]; exact Equiv.symm_apply_apply _ _
    rw [hci]
    cases finSumFinEquiv.symm l <;> rfl
  have hfirst_gamma : ∀ i : Fin k,
      gammaJ M_flag (scaleX E B) (Fin.castAdd r i) =
      gammaJ M_id (scaleX E B) (Fin.castAdd r i) := fun i => by
    unfold gammaJ
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    unfold gsDist gsVec
    have hspan : prevRowSpan (M_flag.map fun a => σ (a : E)) (scaleX E B) (Fin.castAdd r i) =
        prevRowSpan (M_id.map fun a => σ (a : E)) (scaleX E B) (Fin.castAdd r i) := by
      unfold prevRowSpan
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
      constructor <;> rintro ⟨i', hi', rfl⟩
      · have hik : i'.val < k := Nat.lt_trans hi' i.isLt
        have hi'_eq : i' = Fin.castAdd r ⟨i'.val, hik⟩ := Fin.ext rfl
        refine ⟨i', hi', ?_⟩
        rw [hi'_eq]; exact (hfirst_row σ ⟨i'.val, hik⟩).symm
      · have hik : i'.val < k := Nat.lt_trans hi' i.isLt
        have hi'_eq : i' = Fin.castAdd r ⟨i'.val, hik⟩ := Fin.ext rfl
        refine ⟨i', hi', ?_⟩
        rw [hi'_eq]; exact hfirst_row σ ⟨i'.val, hik⟩
    simp only [hfirst_row σ i, hspan]
  unfold predictor
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hleft :
      (∑ i : Fin k, h_flag (Fin.castAdd r i) * (bL + gammaJ M_flag (scaleX E B) (Fin.castAdd r i))) =
      ∑ i : Fin k, h_id (Fin.castAdd r i) * (bL + gammaJ M_id (scaleX E B) (Fin.castAdd r i)) :=
    Finset.sum_congr rfl fun i _ => by
      simp only [h_flag, h_id, Fin.addCases_left, hfirst_gamma i]
  rw [hleft, add_sub_add_left_eq_sub]
  have hr_flag :
      (∑ j : Fin r, h_flag (Fin.natAdd k j) * (bL + gammaJ M_flag (scaleX E B) (Fin.natAdd k j))) =
      (∑ j : Fin r, t j) * bL +
        ∑ j : Fin r, (t j + w j) * gammaJ M_flag (scaleX E B) (Fin.natAdd k j) := by
    simp only [h_flag, Fin.addCases_right, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hw_zero, add_zero]
  have hr_id :
      (∑ j : Fin r, h_id (Fin.natAdd k j) * (bL + gammaJ M_id (scaleX E B) (Fin.natAdd k j))) =
      (∑ j : Fin r, t j) * bL +
        ∑ j : Fin r, t j * gammaJ M_id (scaleX E B) (Fin.natAdd k j) := by
    simp only [h_id, Fin.addCases_right, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hr_flag, hr_id]
  ring

end PredictorDifferences

end TwoBand.Volume
