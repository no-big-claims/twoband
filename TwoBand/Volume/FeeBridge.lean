import TwoBand.Archimedean.Main
import TwoBand.Core.PresentedFrame

/-!
# M3.7 · Archimedean Fee Enlargement, Scaling, and `eq:Dfee` Cancellation Bridge

Provides the exact analytic & algebraic bridge from `TwoBand.Archimedean.modeRPFBound_calibrated`
(`Archimedean/Main.lean`) to the `Calibrated.fee_le` inequality (`VolumeIneq.lean`,
`spectral-main.tex` eq. `eq:Dfee`, L13016–13077):

1. **Reciprocal Band Enlargement & Continuity (`enlargePiece`, `enlargeList`, `StrictlySeparated`)**:
   - `enlargePiece ε b` expands reciprocal endpoints `[q, p]` to `[q * exp(-ε), p * exp(ε)]`
     (matching frequency enlargement `[l * exp(-ε), u * exp(ε)]`),
   - `enlargeList_disjoint_of_strictlySeparated`: for any strictly separated list `J` of
     nondegenerate pieces (`q < p`), `enlargeList ε J` preserves `DisjointInteriors` and `q < p`
     for all sufficiently small `ε ≥ 0`,
   - `abs_R_enlargeList_sub_le`: explicit `O(ε)` Lipschitz bound for `R (enlargeList ε J) - R J`,
   - `A_avg_scale`: exact linear scaling `A_avg conjOf (J.map (BandPiece.scale ht)) = t * A_avg conjOf J`,
   - `tendsto_A_avg_enlargeList`: right-continuity `A_avg conjOf (enlargeList ε J) → A_avg conjOf J`
     as `ε → 0⁺` (using global continuity `Real.continuous_mul_log` of `s ↦ s log s` on `ℝ`).
2. **Exact `(1/2) log(2π e)` Cancellation & `eq:Dfee` Identity**:
   - `R2_slot_eq_R_slot_of_bool`: for any `{0, 1}`-valued profile `d`, `R2_slot F d = R_slot F d`,
   - `sum_R_slot_d_leaf_eq`: `∑ l, R_slot pf.F_data (pf.pres.d_leaf j l) = pf.X.R_pkt j`,
   - `archimedean_leaf_cancellation`: exact cancellation of `-(1/2)(1 + log(2π))` from `log Y`
     against `+(1/2)(1 + log(2π))` in `A_avg`, producing
     `W_α * R(d) + (1 / c_l) * (W_energy(d) + C_slot(d) + R(d) * ℓ_α / e)`,
   - `sum_Dfee_identity`: sums over all `(j : pf.pres.ιP, l : Fin pf.pres.D.numLeaves)` to match
     `width * mass + energy + leaf + old` in `VolumeIneq.Calibrated.fee_le`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real Filter Topology
open TwoBand.Archimedean TwoBand.Height TwoBand.Core
open scoped BigOperators Classical

/-! ## Section 1 · BandPiece Enlargement, Scaling, and `A_avg` Continuity -/

section BandEnlargement

variable {G : Type*}

/-- Enlarge a reciprocal `BandPiece` `[q, p]` by `ε ≥ 0` to `[q * exp(-ε), p * exp(ε)]`
(corresponding to enlarging the frequency band `[1/p, 1/q]` to `[1/p * exp(-ε), 1/q * exp(ε)]`). -/
def enlargePiece {ε : ℝ} (hε : 0 ≤ ε) (b : BandPiece G) : BandPiece G where
  q := b.q * Real.exp (-ε)
  p := b.p * Real.exp ε
  label := b.label
  hq_pos := mul_pos b.hq_pos (Real.exp_pos _)
  hle := by
    have h1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    calc b.q * Real.exp (-ε)
        ≤ b.q * 1 := mul_le_mul_of_nonneg_left h1 b.hq_pos.le
      _ = b.q := mul_one _
      _ ≤ b.p := b.hle
      _ = b.p * 1 := (mul_one _).symm
      _ ≤ b.p * Real.exp ε := mul_le_mul_of_nonneg_left h2 b.hp_pos.le

lemma enlargePiece_label {ε : ℝ} (hε : 0 ≤ ε) (b : BandPiece G) :
    (enlargePiece hε b).label = b.label := rfl

lemma enlargePiece_zero (b : BandPiece G) :
    enlargePiece (le_refl 0) b = b := by
  cases b
  simp [enlargePiece]

lemma enlargePiece_strict {ε : ℝ} (hε : 0 ≤ ε) {b : BandPiece G} (hb : b.q < b.p) :
    (enlargePiece hε b).q < (enlargePiece hε b).p := by
  dsimp only [enlargePiece]
  have h1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  calc b.q * Real.exp (-ε)
      ≤ b.q * 1 := mul_le_mul_of_nonneg_left h1 b.hq_pos.le
    _ = b.q := mul_one _
    _ < b.p := hb
    _ = b.p * 1 := (mul_one _).symm
    _ ≤ b.p * Real.exp ε := mul_le_mul_of_nonneg_left h2 b.hp_pos.le

lemma enlargePiece_scale_comm {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) (b : BandPiece G) :
    enlargePiece hε (b.scale ht) = (enlargePiece hε b).scale ht := by
  cases b
  dsimp only [enlargePiece, BandPiece.scale]
  congr 1 <;> ring

/-- Enlarge every piece in a list `J` by `ε ≥ 0`. -/
def enlargeList {ε : ℝ} (hε : 0 ≤ ε) (J : List (BandPiece G)) : List (BandPiece G) :=
  J.map (enlargePiece hε)

@[simp] lemma enlargeList_length {ε : ℝ} (hε : 0 ≤ ε) (J : List (BandPiece G)) :
    (enlargeList hε J).length = J.length := by
  simp [enlargeList]

lemma enlargeList_get {ε : ℝ} (hε : 0 ≤ ε) (J : List (BandPiece G))
    (k : Fin (enlargeList hε J).length) :
    (enlargeList hε J).get k = enlargePiece hε (J.get (finCongr (enlargeList_length hε J) k)) := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp only [enlargeList, List.getElem_map]
  rfl

lemma enlargeList_zero (J : List (BandPiece G)) :
    enlargeList (le_refl 0) J = J := by
  unfold enlargeList
  conv_rhs => rw [← List.map_id J]
  exact List.map_congr_left fun b _ => enlargePiece_zero b

lemma enlargeList_scale_comm {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) (J : List (BandPiece G)) :
    enlargeList hε (J.map (BandPiece.scale ht)) = (enlargeList hε J).map (BandPiece.scale ht) := by
  simp only [enlargeList, List.map_map]
  exact List.map_congr_left fun b _ => enlargePiece_scale_comm hε ht b

/-- Same-label pieces in `J` are strictly separated (no touching endpoints). -/
def StrictlySeparated (J : List (BandPiece G)) : Prop :=
  ∀ i j : Fin J.length, i ≠ j → (J.get i).label = (J.get j).label →
    (J.get i).p < (J.get j).q ∨ (J.get j).p < (J.get i).q

lemma StrictlySeparated.scale {t : ℝ} (ht : 0 < t) {J : List (BandPiece G)}
    (hsep : StrictlySeparated J) :
    StrictlySeparated (J.map (BandPiece.scale ht)) := by
  intro i j hij hlab
  let e : Fin (J.map (BandPiece.scale ht)).length ≃ Fin J.length := finCongr (by simp)
  have hne : e i ≠ e j := fun h => hij (e.injective h)
  have hget : ∀ k : Fin (J.map (BandPiece.scale ht)).length,
      (J.map (BandPiece.scale ht)).get k = (J.get (e k)).scale ht := fun k => by simp [e]
  rw [hget i, hget j] at hlab ⊢
  dsimp only [BandPiece.scale] at hlab ⊢
  rcases hsep (e i) (e j) hne hlab with hlt | hlt
  · left; exact mul_lt_mul_of_pos_left hlt ht
  · right; exact mul_lt_mul_of_pos_left hlt ht

/-- For any strictly separated list `J`, `enlargeList ε J` preserves `DisjointInteriors`
for all sufficiently small `ε ≥ 0`. -/
theorem enlargeList_disjoint_of_strictlySeparated (J : List (BandPiece G))
    (hsep : StrictlySeparated J) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ) (hε : 0 ≤ ε), ε < ε₀ →
      DisjointInteriors (enlargeList hε J) := by
  -- For each pair `(i, j)` with `i ≠ j` and same label, pick `δ(i, j) > 0` keeping them separated.
  have hpair : ∀ p : Fin J.length × Fin J.length,
      ∃ δ : ℝ, 0 < δ ∧ ∀ (ε : ℝ) (hε : 0 ≤ ε), ε < δ →
        p.1 ≠ p.2 → (J.get p.1).label = (J.get p.2).label →
        (enlargePiece hε (J.get p.1)).p ≤ (enlargePiece hε (J.get p.2)).q ∨
        (enlargePiece hε (J.get p.2)).p ≤ (enlargePiece hε (J.get p.1)).q := fun ⟨i, j⟩ => by
    by_cases hcond : i ≠ j ∧ (J.get i).label = (J.get j).label
    · rcases hsep i j hcond.1 hcond.2 with hlt | hlt
      · let δ : ℝ := (1 / 2 : ℝ) * Real.log ((J.get j).q / (J.get i).p)
        have hrat : 1 < (J.get j).q / (J.get i).p := (one_lt_div (J.get i).hp_pos).mpr hlt
        have hδ : 0 < δ := mul_pos (by norm_num) (Real.log_pos hrat)
        refine ⟨δ, hδ, fun ε hε hltδ _ _ => Or.inl ?_⟩
        dsimp only [enlargePiece]
        have h2ε : 2 * ε ≤ Real.log ((J.get j).q / (J.get i).p) := by
          have hltδ' : ε < (1 / 2 : ℝ) * Real.log ((J.get j).q / (J.get i).p) := hltδ
          linarith
        have hexp : Real.exp (2 * ε) ≤ (J.get j).q / (J.get i).p := by
          calc Real.exp (2 * ε) ≤ Real.exp (Real.log ((J.get j).q / (J.get i).p)) :=
                Real.exp_le_exp.mpr h2ε
            _ = (J.get j).q / (J.get i).p := Real.exp_log (div_pos (J.get j).hq_pos (J.get i).hp_pos)
        have hmul : (J.get i).p * Real.exp (2 * ε) ≤ (J.get j).q := by
          have := mul_le_mul_of_nonneg_left hexp (J.get i).hp_pos.le
          rwa [mul_div_cancel₀ _ (J.get i).hp_pos.ne'] at this
        have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-ε)).le
        calc (J.get i).p * Real.exp ε
            = (J.get i).p * Real.exp (2 * ε) * Real.exp (-ε) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ (J.get j).q * Real.exp (-ε) := hmul2
      · let δ : ℝ := (1 / 2 : ℝ) * Real.log ((J.get i).q / (J.get j).p)
        have hrat : 1 < (J.get i).q / (J.get j).p := (one_lt_div (J.get j).hp_pos).mpr hlt
        have hδ : 0 < δ := mul_pos (by norm_num) (Real.log_pos hrat)
        refine ⟨δ, hδ, fun ε hε hltδ _ _ => Or.inr ?_⟩
        dsimp only [enlargePiece]
        have h2ε : 2 * ε ≤ Real.log ((J.get i).q / (J.get j).p) := by
          have hltδ' : ε < (1 / 2 : ℝ) * Real.log ((J.get i).q / (J.get j).p) := hltδ
          linarith
        have hexp : Real.exp (2 * ε) ≤ (J.get i).q / (J.get j).p := by
          calc Real.exp (2 * ε) ≤ Real.exp (Real.log ((J.get i).q / (J.get j).p)) :=
                Real.exp_le_exp.mpr h2ε
            _ = (J.get i).q / (J.get j).p := Real.exp_log (div_pos (J.get i).hq_pos (J.get j).hp_pos)
        have hmul : (J.get j).p * Real.exp (2 * ε) ≤ (J.get i).q := by
          have := mul_le_mul_of_nonneg_left hexp (J.get j).hp_pos.le
          rwa [mul_div_cancel₀ _ (J.get j).hp_pos.ne'] at this
        have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-ε)).le
        calc (J.get j).p * Real.exp ε
            = (J.get j).p * Real.exp (2 * ε) * Real.exp (-ε) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ (J.get i).q * Real.exp (-ε) := hmul2
    · refine ⟨1, zero_lt_one, fun _ _ _ hne hlab => absurd ⟨hne, hlab⟩ hcond⟩
  choose δ hδ_pos hδ_spec using hpair
  let S : Finset ℝ := insert 1 (Finset.univ.image δ)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε₀ : ℝ := S.min' hS_ne
  have hε₀_pos : 0 < ε₀ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hx' with ⟨p, _, rfl⟩
      exact hδ_pos p
  refine ⟨ε₀, hε₀_pos, fun ε hε hlt i j hij hlab => ?_⟩
  let e : Fin (enlargeList hε J).length ≃ Fin J.length := finCongr (enlargeList_length hε J)
  have hne : e i ≠ e j := fun h => hij (e.injective h)
  have hget : ∀ k : Fin (enlargeList hε J).length,
      (enlargeList hε J).get k = enlargePiece hε (J.get (e k)) := enlargeList_get hε J
  rw [hget i, hget j] at hlab ⊢
  have hε_le : ε < δ (e i, e j) :=
    lt_of_lt_of_le hlt (Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ _))))
  exact hδ_spec (e i, e j) ε hε hε_le hne hlab

/-- Explicit `O(ε)` Lipschitz bound for `R (enlargeList ε J) - R J` on `0 ≤ ε ≤ 1`. -/
theorem abs_R_enlargeList_sub_le (J : List (BandPiece G))
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |R (enlargeList hε J) - R J| ≤
      (2 * ∑ i : Fin J.length, ((J.get i).p + (J.get i).q)) * ε := by
  have hexp_pos : Real.exp ε - 1 ≤ 2 * ε := by
    have h1 := Real.exp_bound (x := ε) (n := 1) (by rw [abs_of_nonneg hε]; exact hε1) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at h1
    have h2 : |Real.exp ε - 1| ≤ ε * 2 := by
      simpa [abs_of_nonneg hε] using h1
    have hnn : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
    rw [abs_of_nonneg hnn] at h2
    linarith
  have hexp_neg : 1 - Real.exp (-ε) ≤ ε := by
    have h := Real.add_one_le_exp (-ε)
    linarith
  have hR_eq : R (enlargeList hε J) =
      ∑ i : Fin J.length, ((J.get i).p * Real.exp ε - (J.get i).q * Real.exp (-ε)) := by
    unfold R
    refine Finset.sum_equiv (finCongr (enlargeList_length hε J)) (by simp) fun i _ => ?_
    rw [enlargeList_get hε J i]
    rfl
  have hR0_eq : R J = ∑ i : Fin J.length, ((J.get i).p - (J.get i).q) := by
    rfl
  rw [hR_eq, hR0_eq, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hrew : ((J.get i).p * Real.exp ε - (J.get i).q * Real.exp (-ε)) - ((J.get i).p - (J.get i).q) =
      (J.get i).p * (Real.exp ε - 1) + (J.get i).q * (1 - Real.exp (-ε)) := by ring
  rw [hrew]
  have hnn1 : 0 ≤ (J.get i).p * (Real.exp ε - 1) :=
    mul_nonneg (J.get i).hp_pos.le (sub_nonneg.mpr (Real.one_le_exp hε))
  have hnn2 : 0 ≤ (J.get i).q * (1 - Real.exp (-ε)) :=
    mul_nonneg (J.get i).hq_pos.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  rw [abs_of_nonneg (add_nonneg hnn1 hnn2)]
  have hle1 : (J.get i).p * (Real.exp ε - 1) ≤ (J.get i).p * (2 * ε) :=
    mul_le_mul_of_nonneg_left hexp_pos (J.get i).hp_pos.le
  have hle2 : (J.get i).q * (1 - Real.exp (-ε)) ≤ (J.get i).q * (2 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (J.get i).hq_pos.le
  linarith

/-- Linear scaling of `A_avg` under reciprocal coordinate dilation `t > 0`. -/
theorem A_avg_scale {ι : Type*} [DecidableEq G] [Fintype ι]
    (conjOf : ι → G → G) {t : ℝ} (ht : 0 < t)
    {J : List (BandPiece G)} (hdisj : DisjointInteriors J) :
    A_avg conjOf (J.map (BandPiece.scale ht)) = t * A_avg conjOf J := by
  unfold A_avg
  simp_rw [A_c_scale ht hdisj, ← Finset.mul_sum]
  ring

/-- Global continuity of `s ↦ g s = s * log s` on `ℝ`. -/
private lemma continuous_kernel_g : Continuous TwoBand.Archimedean.g :=
  Real.continuous_mul_log

/-- Right-continuity of `A_c` as the enlargement parameter `ε → 0⁺`. -/
theorem tendsto_A_c_enlargeList [DecidableEq G] (c : G → G) (J : List (BandPiece G)) :
    Tendsto (fun ε : {x : ℝ // 0 ≤ x} => A_c c (enlargeList ε.2 J))
      (𝓝 ⟨0, le_refl 0⟩) (𝓝 (A_c c J)) := by
  -- Express `A_c c (enlargeList ε.2 J)` directly in terms of `J.length` and `ε.1`,
  -- then use continuity of `Real.exp` and `TwoBand.Archimedean.g`.
  let singleOf (i : Fin J.length) (x : ℝ) : ℝ :=
    let b := J.get i
    let qx := b.q * Real.exp (-x)
    let px := b.p * Real.exp x
    (1 - Real.eulerMascheroniConstant) * (px - qx) +
      TwoBand.Archimedean.g px - TwoBand.Archimedean.g qx - TwoBand.Archimedean.g (px - qx)
  let sameOf (i j : Fin J.length) (x : ℝ) : ℝ :=
    let b₁ := J.get i
    let b₂ := J.get j
    TwoBand.Archimedean.g |b₂.p * Real.exp x - b₁.q * Real.exp (-x)| -
      TwoBand.Archimedean.g |b₂.p * Real.exp x - b₁.p * Real.exp x| -
      TwoBand.Archimedean.g |b₂.q * Real.exp (-x) - b₁.q * Real.exp (-x)| +
      TwoBand.Archimedean.g |b₂.q * Real.exp (-x) - b₁.p * Real.exp x|
  let conjOf' (i j : Fin J.length) (x : ℝ) : ℝ :=
    let b₁ := J.get i
    let b₂ := J.get j
    TwoBand.Archimedean.g (b₂.p * Real.exp x + b₁.p * Real.exp x) -
      TwoBand.Archimedean.g (b₂.p * Real.exp x + b₁.q * Real.exp (-x)) -
      TwoBand.Archimedean.g (b₂.q * Real.exp (-x) + b₁.p * Real.exp x) +
      TwoBand.Archimedean.g (b₂.q * Real.exp (-x) + b₁.q * Real.exp (-x))
  let F (x : ℝ) : ℝ :=
    (1 / 2 : ℝ) *
      ((∑ i : Fin J.length, singleOf i x) -
        (∑ i : Fin J.length, ∑ j : Fin J.length,
          if i < j ∧ (J.get i).label = (J.get j).label then sameOf i j x else 0) -
        (∑ i : Fin J.length, ∑ j : Fin J.length,
          if i < j ∧ (J.get i).label = c (J.get j).label then conjOf' i j x else 0))
  have hF_eq : ∀ ε : {x : ℝ // 0 ≤ x}, A_c c (enlargeList ε.2 J) = F ε.1 := fun ε => by
    unfold A_c twoA_c F
    let e : Fin (enlargeList ε.2 J).length ≃ Fin J.length := finCongr (enlargeList_length ε.2 J)
    have hget : ∀ k : Fin (enlargeList ε.2 J).length,
        (enlargeList ε.2 J).get k = enlargePiece ε.2 (J.get (e k)) := enlargeList_get ε.2 J
    have hlt_e : ∀ i j : Fin (enlargeList ε.2 J).length, i < j ↔ e i < e j := fun _ _ => Iff.rfl
    congr 1
    congr 1
    · congr 1
      · refine Finset.sum_equiv e (by simp) fun i _ => ?_
        rw [hget i]; rfl
      · refine Finset.sum_equiv e (by simp) fun i _ =>
          Finset.sum_equiv e (by simp) fun j _ => ?_
        simp only [hget, hlt_e, enlargePiece_label]
        split_ifs <;> rfl
    · refine Finset.sum_equiv e (by simp) fun i _ =>
        Finset.sum_equiv e (by simp) fun j _ => ?_
      simp only [hget, hlt_e, enlargePiece_label]
      split_ifs <;> rfl
  have hF_zero : F 0 = A_c c J := by
    have h0 := hF_eq ⟨0, le_refl 0⟩
    rw [enlargeList_zero] at h0
    exact h0.symm
  have hF_cont : Continuous F := by
    have hcg : Continuous TwoBand.Archimedean.g := continuous_kernel_g
    have hs : ∀ i : Fin J.length, Continuous (singleOf i) := fun i => by
      dsimp only [singleOf]
      fun_prop
    have hsm : ∀ i j : Fin J.length, Continuous (sameOf i j) := fun i j => by
      dsimp only [sameOf]
      fun_prop
    have hcj : ∀ i j : Fin J.length, Continuous (conjOf' i j) := fun i j => by
      dsimp only [conjOf']
      fun_prop
    dsimp only [F]
    refine continuous_const.mul ((continuous_finsetSum _ fun i _ => hs i).sub
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_) |>.sub
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_))
    · by_cases h : i < j ∧ (J.get i).label = (J.get j).label
      · simp only [h]; exact hsm i j
      · simp only [h, ↓reduceIte]; exact continuous_const
    · by_cases h : i < j ∧ (J.get i).label = c (J.get j).label
      · simp only [h]; exact hcj i j
      · simp only [h, ↓reduceIte]; exact continuous_const
  have hcomp : Continuous (fun ε : {x : ℝ // 0 ≤ x} => F ε.1) := hF_cont.comp continuous_subtype_val
  simpa only [hF_eq, hF_zero] using hcomp.tendsto ⟨0, le_refl 0⟩

/-- Right-continuity of `A_avg` as the enlargement parameter `ε → 0⁺`. -/
theorem tendsto_A_avg_enlargeList {ι : Type*} [DecidableEq G] [Fintype ι]
    (conjOf : ι → G → G) (J : List (BandPiece G)) :
    Tendsto (fun ε : {x : ℝ // 0 ≤ x} => A_avg conjOf (enlargeList ε.2 J))
      (𝓝 ⟨0, le_refl 0⟩) (𝓝 (A_avg conjOf J)) := by
  unfold A_avg
  exact (tendsto_finsetSum Finset.univ fun e _ =>
    tendsto_A_c_enlargeList (conjOf e) J).const_mul _

end BandEnlargement

/-! ## Section 2 · Exact `(1/2) log(2π e)` Cancellation & `eq:Dfee` Assembly -/

section DfeeCancellation

/-- For any `{0, 1}`-valued profile `d`, `d g u ^ 2 = d g u`, so `R2_slot F d = R_slot F d`. -/
theorem R2_slot_eq_R_slot_of_bool (F : CyclotomicFieldData) {d : F.G → ℝ → ℝ}
    (hbool : ∀ g u, d g u = 0 ∨ d g u = 1) :
    R2_slot F d = R_slot F d := by
  unfold R2_slot R_slot
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  unfold R_int
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have hsq : d g u ^ 2 = d g u := by
    rcases hbool g u with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  dsimp only
  rw [hsq]

/-- For every packet `j : pf.pres.ιP`, the sum of leaf reciprocal masses equals `pf.X.R_pkt j`. -/
theorem sum_R_slot_d_leaf_eq {S : TwoBandSpec} (pf : PresentedFrame S) (j : pf.pres.ιP) :
    ∑ l : Fin pf.pres.D.numLeaves, R_slot pf.F_data (pf.pres.d_leaf j l) = pf.X.R_pkt j := by
  rw [pf.hX_R_pkt j]
  unfold R_slot
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hint : ∀ l : Fin pf.pres.D.numLeaves,
      MeasureTheory.IntegrableOn
        (fun u : ℝ => ((pf.pres.d_leaf j l g u : ℝ) : ℂ) / (u : ℂ) ^ 2)
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume := fun l => by
    have hm := ((pf.pres.hleaf_spec j l).1 g).toComplex.integrableOn_mellin (1 : ℂ)
    refine hm.congr_fun (fun u _ => ?_) measurableSet_Ioi
    have hpow : (u : ℂ) ^ (-(1 : ℂ) - 1) = ((u : ℂ) ^ 2)⁻¹ := by
      rw [show -(1 : ℂ) - 1 = (-2 : ℤ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_two, sq]
    dsimp only
    rw [hpow]
    exact (div_eq_mul_inv _ _).symm
  rw [← Complex.re_sum]
  congr 1
  unfold R_int
  rw [← MeasureTheory.integral_finsetSum _ fun l _ => hint l]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  dsimp only
  rw [← Finset.sum_div, ← pf.pres.hpkt_sum j g u]
  push_cast
  rfl

/-- **Exact `(1/2) log(2π e)` Cancellation (`spectral-main.tex` L13043–13075):**
combining `log Y = c_l W_α + (ℓ_α + B(d)) / e + D_E / 2 - (1/2) log(2π e)` with
`A_avg = A_Gamma(d) + (1/2) log(2π e) * R(d)` cancels `(1/2)(1 + log(2π))` to exact zero
and recovers `W_α * R(d) + (1 / c_l) * (W_energy(d) + C_slot(d) + R(d) * ℓ_α / e)`! -/
theorem archimedean_leaf_cancellation (F : CyclotomicFieldData)
    {d : F.G → ℝ → ℝ} (hstep : IsRealSlotStepProfile d)
    (hbool : ∀ g u, d g u = 0 ∨ d g u = 1)
    {c_l : ℝ} (hc_l : c_l ≠ 0) (W_α ℓ_α : ℝ) :
    let e : ℝ := (Fintype.card F.G : ℝ)
    let log2pie : ℝ := (1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi))
    (R_slot F d / c_l) * (c_l * W_α + (ℓ_α + B_slot F d) / e + D_E F / 2 - log2pie) +
      (1 / c_l) * (A_Gamma F d + log2pie * R_slot F d) =
    W_α * R_slot F d +
      (1 / c_l) * (W_energy F d + C_slot F d + R_slot F d * ℓ_α / e) := by
  intro e log2pie
  have hW := W_energy_eq_explicit F hstep
  rw [R2_slot_eq_R_slot_of_bool F hbool] at hW
  have hWC : W_energy F d + C_slot F d =
      A_Gamma F d + (D_E F / 2) * R_slot F d + B_slot F d * R_slot F d / e := by
    dsimp only [e]
    linarith [hW]
  rw [hWC]
  field_simp [hc_l]
  ring

/-- **Exact `eq:Dfee` Sum Assembly (`spectral-main.tex` L13016–13022):**
summing the cancelled leaf contributions over all `(j : pf.pres.ιP, l : Fin pf.pres.D.numLeaves)`
yields `W_bar * mass + energy + leaf + old` matching `VolumeIneq.Calibrated.fee_le`! -/
theorem sum_Dfee_identity {S : TwoBandSpec} (pf : PresentedFrame S)
    (W_bar : ℝ) (ℓ_bar : Fin pf.pres.D.numLeaves → ℝ) :
    let e : ℝ := (Fintype.card pf.F_data.G : ℝ)
    ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
        (W_bar * R_slot pf.F_data (pf.pres.d_leaf j l) +
          (1 / pf.pres.D.leafShare l) *
            (W_energy pf.F_data (pf.pres.d_leaf j l) +
              C_slot pf.F_data (pf.pres.d_leaf j l) +
              R_slot pf.F_data (pf.pres.d_leaf j l) * ℓ_bar l / e)) =
      W_bar * (∑ j : pf.pres.ιP, pf.X.R_pkt j) +
        (∑ j : pf.pres.ιP, pf.X.leafEnergySum j) +
        (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
          C_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) +
        (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
          R_slot pf.F_data (pf.pres.d_leaf j l) * ℓ_bar l / (pf.pres.D.leafShare l * e)) := by
  intro e
  have h1 : ∀ j : pf.pres.ιP,
      ∑ l : Fin pf.pres.D.numLeaves,
        (W_bar * R_slot pf.F_data (pf.pres.d_leaf j l) +
          (1 / pf.pres.D.leafShare l) *
            (W_energy pf.F_data (pf.pres.d_leaf j l) +
              C_slot pf.F_data (pf.pres.d_leaf j l) +
              R_slot pf.F_data (pf.pres.d_leaf j l) * ℓ_bar l / e)) =
      W_bar * pf.X.R_pkt j +
        pf.X.leafEnergySum j +
        (∑ l : Fin pf.pres.D.numLeaves,
          C_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) +
        (∑ l : Fin pf.pres.D.numLeaves,
          R_slot pf.F_data (pf.pres.d_leaf j l) * ℓ_bar l / (pf.pres.D.leafShare l * e)) := fun j => by
    rw [pf.hX_leaf j]
    have hterm : ∀ l : Fin pf.pres.D.numLeaves,
        W_bar * R_slot pf.F_data (pf.pres.d_leaf j l) +
          (1 / pf.pres.D.leafShare l) *
            (W_energy pf.F_data (pf.pres.d_leaf j l) +
              C_slot pf.F_data (pf.pres.d_leaf j l) +
              R_slot pf.F_data (pf.pres.d_leaf j l) * ℓ_bar l / e) =
        W_bar * R_slot pf.F_data (pf.pres.d_leaf j l) +
          W_energy pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l +
          C_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l +
          R_slot pf.F_data (pf.pres.d_leaf j l) * ℓ_bar l / (pf.pres.D.leafShare l * e) :=
      fun l => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_R_slot_d_leaf_eq pf j]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]

end DfeeCancellation

/-! ## Section 3 · Quantitative `JointGroup` Fee Bound & Old-Marker Vanishing -/

section QuantitativeFee

/-- Single-group quantitative upper bound turning `modeRPFBound_calibrated`'s summand
`ω_g * d_g * (R(J_ε) log Y + A_avg(J_ε) + R(J_ε) * (1/2 + C_* (N-1)) / Y)` into the exact
nominal term `R(J_0) * log_nom + A_avg(J_0)` plus explicit vanishing error terms! -/
theorem group_fee_calibrated_le
    {ω_ratio R_J R_0 logY logY_nom A_eps A_0 tail_const Y_val : ℝ}
    (hω_pos : 0 ≤ ω_ratio) (hR_nn : 0 ≤ R_J) (hY_ge : 1 ≤ Y_val)
    (htail_nn : 0 ≤ tail_const)
    (hlogY_le : logY ≤ logY_nom) :
    ω_ratio * (R_J * logY + A_eps + R_J * tail_const / Y_val) ≤
      (R_0 * logY_nom + A_0) +
        (|ω_ratio - 1| * (|R_0 * logY_nom + A_0| + |R_J - R_0| * |logY_nom| +
            |A_eps - A_0| + R_J * tail_const / Y_val) +
          |R_J - R_0| * |logY_nom| + |A_eps - A_0| + R_J * tail_const / Y_val) := by
  have h1 : R_J * logY ≤ R_J * logY_nom := mul_le_mul_of_nonneg_left hlogY_le hR_nn
  have h2 : R_J * logY_nom ≤ R_0 * logY_nom + |R_J - R_0| * |logY_nom| := by
    have hab : (R_J - R_0) * logY_nom ≤ |R_J - R_0| * |logY_nom| := by
      rw [← abs_mul]; exact le_abs_self _
    linarith
  have h3 : A_eps ≤ A_0 + |A_eps - A_0| := by linarith [le_abs_self (A_eps - A_0)]
  set main := R_0 * logY_nom + A_0
  set rem := |R_J - R_0| * |logY_nom| + |A_eps - A_0| + R_J * tail_const / Y_val
  have hrem_nn : 0 ≤ rem := by
    dsimp only [rem]
    have ht : 0 ≤ R_J * tail_const / Y_val := div_nonneg (mul_nonneg hR_nn htail_nn) (by linarith)
    positivity
  have hinner : R_J * logY + A_eps + R_J * tail_const / Y_val ≤ main + rem := by
    dsimp only [main, rem]; linarith
  have hmul : ω_ratio * (R_J * logY + A_eps + R_J * tail_const / Y_val) ≤ ω_ratio * (main + rem) :=
    mul_le_mul_of_nonneg_left hinner hω_pos
  have hsplit : ω_ratio * (main + rem) = (main + rem) + (ω_ratio - 1) * (main + rem) := by ring
  have htail : (ω_ratio - 1) * (main + rem) ≤ |ω_ratio - 1| * (|main| + rem) := by
    calc (ω_ratio - 1) * (main + rem)
        ≤ |(ω_ratio - 1) * (main + rem)| := le_abs_self _
      _ = |ω_ratio - 1| * |main + rem| := abs_mul _ _
      _ ≤ |ω_ratio - 1| * (|main| + |rem|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ = |ω_ratio - 1| * (|main| + rem) := by rw [abs_of_nonneg hrem_nn]
  linarith

/-- Any band `D` with lower endpoint `D.lo ≥ exp(G - ε)` has reciprocal width `D.width ≤ exp(-G + ε)`. -/
lemma band_width_le_exp_neg {D : OAI.NumberTheory.Beal.Band} {M : ℝ}
    (hlo : Real.exp M ≤ D.lo) :
    D.width ≤ Real.exp (-M) := by
  have hw : D.width = 1 / D.lo - 1 / D.hi := rfl
  rw [hw, Real.exp_neg, ← one_div]
  have h1 : 1 / D.lo ≤ 1 / Real.exp M :=
    one_div_le_one_div_of_le (Real.exp_pos M) hlo
  have h2 : 0 ≤ 1 / D.hi := div_nonneg zero_le_one D.hi_pos.le
  linarith

/-- Polynomial times decaying exponential tends to zero: `((G : ℝ) ^ m) * exp (-G) → 0`. -/
lemma tendsto_pow_mul_exp_neg_nat (m : ℕ) :
    Tendsto (fun G : ℕ => ((G : ℝ) ^ m) * Real.exp (-(G : ℝ))) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  exact h.comp tendsto_natCast_atTop_atTop

end QuantitativeFee

end TwoBand.Volume
