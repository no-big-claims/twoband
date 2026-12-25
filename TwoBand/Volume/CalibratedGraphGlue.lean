import TwoBand.Volume.CalibratedGraphPrep
import TwoBand.Volume.D5PriorExchange
import TwoBand.Calibration.BackgroundPrice
import TwoBand.Calibration.ConjugateRun
import TwoBand.Volume.NeutralSub
import OAI.NumberTheory.Beal.Width.Sphere

/-!
# M3.9b · Final TheoremC-Independent Glue Bridges for `CalibratedGraphs.lean` (§§8.4–8.6)

Standalone glue module (zero dependency on `TwoBand.Calibration.TheoremC`) delivering the five
remaining structural lemmas needed by `TwoBand.Volume.CalibratedGraphs`:

1. **Section 1 · `frameMarkingSlots` Weight & Pivot-Width Identities**:
   - `leafWeight_frameMarkingSlots_pkt`: exact match with `B_slot pf.F_data (pf.pres.d_leaf j l)`,
   - `rowWeight_frameMarkingSlots_eq_augmentedWeights`: exact match with `augmentedWeights`,
   - `sum_pivotWidth_frameBlock_eq_price`: exact block pivot-width sum `= pf.X.price (eB blk)`.
2. **Section 2 · `sphereTerm` Identity**:
   - `sphereTerm_EM_eq`: `Width.sphereTerm (EM spec.base pf.M) = D_E pf.F_data / 2 - (1 / 2) * (1 + log (2 * π))`.
3. **Section 3 · `eq:D5prior` Enlarged-Marker Window, Leaf-Contact, & Prefix `Afford` Bridges**:
   - `enlargeBand_split_afford`: reading a pure window on `enlargeBand ε D` over `D` costs `≤ ω * (2 * ε * H)`,
   - `prior_leaf_markers_afford`: reading all enlarged leaf markers on `(j, l)` from `⊥` costs
     `≤ ω * (H * B_slot (d_leaf j l) - C_v(d_leaf j l) / c_l + 2 * ε * H * active_count)`,
   - `prior_prefix_tap_le_bpre`: prefix tap `≤ b_pre.raw.read`,
   - `prior_jet_prime_le`: `jet_supply_X_primed` supplies `J_prime.raw.read`.
4. **Section 4 · `HasOrderJet` Bridge for `filteredJetSupply_of_triangularization`**:
   - `hasOrderJet_of_jet_supply_diff`: converts `Frame.jet` on `x` + exact difference-form tap `x - y`
     into `HasOrderJet` on `y`.
5. **Section 5 · `Afford`-to-`TestPrice` & Pure-Window Helpers**:
   - `cost_le_of_afford_bot`, `cost_le_of_afford_over`, `win_marker_all_spec`, `tap_all_spec`.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real Filter Topology NumberField Matrix
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.Jets
open TwoBand.Archimedean TwoBand.Calibration TwoBand.Calibration.Period TwoBand.Jets
open TwoBand.Height TwoBand.Height.MetricFlag TwoBand.Core
open scoped BigOperators Classical OAI.NumberTheory.Beal.Jets

/-! ## Section 1 · `frameMarkingSlots` Weight & Pivot-Width Identities -/

section PivotAndWeightBridge

variable {spec : TwoBandSpec}

/-- Exact `leafWeight` identity for `frameMarkingSlots`: on packet row `i` and leaf `l`,
`leafWeight = B_slot pf.F_data (pf.pres.d_leaf (eP.symm i) l)`. -/
theorem leafWeight_frameMarkingSlots_pkt {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (k_ext : ℕ)
    (i : Fin (Fintype.card pf.pres.ιP)) (l : Fin pf.pres.D.numLeaves) :
    leafWeight (frameMarkingSlots fsp k_ext) (Fin.castAdd k_ext i) (dyadicGateTreeEquiv pf.pres.D l) =
      B_slot pf.F_data (pf.pres.d_leaf ((Fintype.equivFin pf.pres.ιP).symm i) l) := by
  unfold leafWeight frameMarkingSlots
  rw [Fintype.sum_prod_type]
  rw [B_slot_eq_sum_len fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
    (pf.pres.d_leaf ((Fintype.equivFin pf.pres.ιP).symm i) l)
    (fun ip g => (fsp.dLeafNat ip g ((Fintype.equivFin pf.pres.ιP).symm i) l : ℝ))
    fsp.hdisj (fun ip g u hu => fsp.hdLeaf_on ip g _ l u hu)
    (fun g u hu => fsp.hdLeaf_out g _ l u hu)]
  refine Finset.sum_congr rfl fun ip _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hmk : (Fin.addCases (motive := fun _ => LeafPath (dyadicGateTree pf.pres.D) → Bool)
      (fun j p => decide (fsp.dLeafNat ip g ((Fintype.equivFin pf.pres.ιP).symm j)
        ((dyadicGateTreeEquiv pf.pres.D).symm p) = 1))
      (fun _ _ => false) (Fin.castAdd k_ext i) (dyadicGateTreeEquiv pf.pres.D l)) =
      decide (fsp.dLeafNat ip g ((Fintype.equivFin pf.pres.ιP).symm i) l = 1) := by
    rw [Fin.addCases_left (motive := fun _ => LeafPath (dyadicGateTree pf.pres.D) → Bool),
      Equiv.symm_apply_apply]
  change (if Fin.addCases (motive := fun _ => LeafPath (dyadicGateTree pf.pres.D) → Bool)
      (fun j p => decide (fsp.dLeafNat ip g ((Fintype.equivFin pf.pres.ιP).symm j)
        ((dyadicGateTreeEquiv pf.pres.D).symm p) = 1))
      (fun _ _ => false) (Fin.castAdd k_ext i) (dyadicGateTreeEquiv pf.pres.D l) = true
    then (fsp.part.piece ip).len else 0) = _
  rw [hmk]
  have hle := fsp.hdLeaf_le ip g ((Fintype.equivFin pf.pres.ιP).symm i) l
  by_cases h1 : fsp.dLeafNat ip g ((Fintype.equivFin pf.pres.ιP).symm i) l = 1
  · simp [h1]
  · have h0 : fsp.dLeafNat ip g ((Fintype.equivFin pf.pres.ιP).symm i) l = 0 := by omega
    simp [h0]

/-- Exact `rowWeight` identity on packet rows of `frameMarkingSlots`. -/
theorem rowWeight_frameMarkingSlots_pkt {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (k_ext : ℕ) (i : Fin (Fintype.card pf.pres.ιP)) :
    rowWeight (frameMarkingSlots fsp k_ext) (Fin.castAdd k_ext i) =
      pf.X.B_pkt ((Fintype.equivFin pf.pres.ιP).symm i) := by
  rw [rowWeight_eq_sum_order, Fintype.sum_prod_type, pf.hX_B_pkt]
  rw [B_slot_eq_sum_len fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
    (pf.pres.q_pkt ((Fintype.equivFin pf.pres.ιP).symm i))
    (fun ip g => (fsp.qPktNat ip g ((Fintype.equivFin pf.pres.ιP).symm i) : ℝ))
    fsp.hdisj (fun ip g u hu => fsp.hqPkt_on ip g _ u hu)
    (fun g u hu => fsp.hqPkt_out g _ u hu)]
  refine Finset.sum_congr rfl fun ip _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [frameMarkingSlots_order_pkt fsp k_ext ip g i]
  change _ * (fsp.part.piece ip).len = (fsp.part.piece ip).len * _
  ring

/-- `rowWeight` vanishes on every auxiliary zero-order row of `frameMarkingSlots`. -/
theorem rowWeight_frameMarkingSlots_ext {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (k_ext : ℕ) (j : Fin k_ext) :
    rowWeight (frameMarkingSlots fsp k_ext) (Fin.natAdd (Fintype.card pf.pres.ιP) j) = 0 := by
  rw [rowWeight_eq_sum_order]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [frameMarkingSlots_order_ext fsp k_ext u j, Nat.cast_zero, zero_mul]

/-- `rowWeight` on the augmented `k_p + r + r` system equals `augmentedWeights` identically! -/
theorem rowWeight_frameMarkingSlots_eq_augmentedWeights {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) :
    let r := frameRank pf
    let k_p := Fintype.card pf.pres.ιP
    let eCast : Fin (k_p + (r + r)) ≃ Fin (k_p + r + r) := finCongr (add_assoc k_p r r).symm
    (fun i => rowWeight (frameMarkingSlots fsp (r + r)) (eCast.symm i)) =
      augmentedWeights (r := r) (fun i => pf.X.B_pkt ((Fintype.equivFin pf.pres.ιP).symm i)) := by
  intro r k_p eCast
  funext i
  unfold augmentedWeights
  refine Fin.addCases (motive := fun i =>
      rowWeight (frameMarkingSlots fsp (r + r)) (eCast.symm i) =
        Fin.addCases (motive := fun _ => ℝ)
          (Fin.addCases (motive := fun _ => ℝ)
            (fun i => pf.X.B_pkt ((Fintype.equivFin pf.pres.ιP).symm i))
            (fun _ => 0))
          (fun _ => 0) i)
    (fun i₁ => ?_) (fun j₂ => ?_) i
  · rw [Fin.addCases_left (motive := fun _ => ℝ)]
    refine Fin.addCases (motive := fun i₁ =>
        rowWeight (frameMarkingSlots fsp (r + r)) (eCast.symm (Fin.castAdd r i₁)) =
          Fin.addCases (motive := fun _ => ℝ)
            (fun i => pf.X.B_pkt ((Fintype.equivFin pf.pres.ιP).symm i))
            (fun _ => 0) i₁)
      (fun j₀ => ?_) (fun j₁ => ?_) i₁
    · rw [Fin.addCases_left (motive := fun _ => ℝ)]
      have hidx : eCast.symm (Fin.castAdd r (Fin.castAdd r j₀)) = Fin.castAdd (r + r) j₀ := Fin.ext rfl
      rw [hidx, rowWeight_frameMarkingSlots_pkt fsp (r + r) j₀]
    · rw [Fin.addCases_right (motive := fun _ => ℝ)]
      have hidx : eCast.symm (Fin.castAdd r (Fin.natAdd k_p j₁)) =
          Fin.natAdd k_p (Fin.castAdd r j₁) := Fin.ext rfl
      rw [hidx, rowWeight_frameMarkingSlots_ext fsp (r + r) (Fin.castAdd r j₁)]
  · rw [Fin.addCases_right (motive := fun _ => ℝ)]
    have hidx : eCast.symm (Fin.natAdd (k_p + r) j₂) = Fin.natAdd k_p (Fin.natAdd r j₂) := by
      apply Fin.ext; simp only [eCast, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
    rw [hidx, rowWeight_frameMarkingSlots_ext fsp (r + r) (Fin.natAdd r j₂)]

private lemma sum_Icc_decide_le (n N : ℕ) (hn : n ≤ N) :
    (∑ a ∈ Finset.Icc 1 N, if a ≤ n then (1 : ℕ) else 0) = n := by
  have hfilt : (Finset.Icc 1 N).filter (fun a => a ≤ n) = Finset.Icc 1 n := by
    ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc]
  simp only [smul_eq_mul, mul_one]; omega

private lemma sum_dite_zero_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : {a : α // p a} → M) :
    (∑ a : α, if h : p a then f ⟨a, h⟩ else 0) = ∑ x : {a : α // p a}, f x := by
  rw [← Finset.sum_filter_of_ne (p := p) (fun _ _ hne => by
    by_contra hnp; exact hne (dite_eq_right hnp))]
  refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
    (fun a ha => dite_eq_left (Finset.mem_filter.mp ha).2)

private lemma augmentedPacketMatrix_castAdd_left {K : Type} [Field K] [NumberField K] {k_p r : ℕ}
    (L_pkt : Matrix (Fin k_p) (Fin r) (𝓞 K)) (A : Matrix (Fin r) (Fin r) (𝓞 K))
    (i₀ : Fin k_p) (j : Fin r) :
    augmentedPacketMatrix L_pkt A (Fin.castAdd r (Fin.castAdd r i₀)) j = L_pkt i₀ j := by
  unfold augmentedPacketMatrix
  rw [Matrix.of_apply, Fin.addCases_left (motive := fun _ => 𝓞 K),
    Fin.addCases_left (motive := fun _ => 𝓞 K)]

/-- **Exact Block Pivot-Width Sum (`sum_pivotWidth_frameBlock_eq_price`):**
for `L_tot` built from `L_pkt` (`(L_pkt i j : E) = (a (eP i) : E) * pf.frame.rows (eP i) (coldColEquiv j)`),
the sum of `pivotWidth L_tot (frameMarkingSlots fsp (r + r))` over block `blk` equals
`pf.X.price (pf.mfr.blockEquiv blk)` identically! -/
theorem sum_pivotWidth_frameBlock_eq_price {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (L_pkt : Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (hL_pkt : ∀ i j, (L_pkt i j : EM spec.base pf.M) =
      (a ((Fintype.equivFin pf.pres.ιP).symm i) : EM spec.base pf.M) *
        pf.frame.rows ((Fintype.equivFin pf.pres.ιP).symm i) (coldColEquiv pf j))
    (blk : Fin (coldNumBlocks pf)) :
    let r := frameRank pf
    let k_p := Fintype.card pf.pres.ιP
    let eCast : Fin (k_p + (r + r)) ≃ Fin (k_p + r + r) := finCongr (add_assoc k_p r r).symm
    let L_tot : Fin (k_p + (r + r)) → Fin r → 𝓞 (EM spec.base pf.M) := fun i j =>
      augmentedPacketMatrix L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf)) (eCast i) j
    ∑ idx : Fin (frameBlockRank pf blk),
        pivotWidth L_tot (frameMarkingSlots fsp (r + r)) (frameColBlockEquiv pf ⟨blk, idx⟩) =
      pf.X.price (pf.mfr.blockEquiv blk) := by
  intro r k_p eCast L_tot
  let E := EM spec.base pf.M
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  let eP := Fintype.equivFin pf.pres.ιP
  let N_leaves : ℕ := (dyadicGateTree pf.pres.D).numLeaves
  have ha_coe_ne : ∀ p : pf.pres.ιP, (a p : E) ≠ 0 := fun p =>
    RingOfIntegers.coe_ne_zero_iff.mpr (ha_ne p)
  have hL_tot_pkt : ∀ (i₀ : Fin k_p) (j : Fin r), L_tot (Fin.castAdd (r + r) i₀) j = L_pkt i₀ j := by
    intro i₀ j
    dsimp only [L_tot]
    have hidx : eCast (Fin.castAdd (r + r) i₀) = Fin.castAdd r (Fin.castAdd r i₀) := Fin.ext rfl
    rw [hidx]
    exact augmentedPacketMatrix_castAdd_left L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf)) i₀ j
  -- Step 1: Rewrite block sum of `pivotInd` at each `(ip, g, a_lvl)` using `levelTri`!
  have hslot_lvl : ∀ (ip : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) (a_lvl : ℕ), 1 ≤ a_lvl →
      (∑ idx : Fin (frameBlockRank pf blk),
        pivotInd L_tot (frameMarkingSlots fsp (r + r) (ip, g)).order a_lvl
          (frameColBlockEquiv pf ⟨blk, idx⟩)) =
      match pf.mfr.blockEquiv blk with
      | none => (Finset.univ.filter fun k_idx : Fin (2 * pf.m + 1) => a_lvl ≤ fsp.qSymNat ip k_idx).card
      | some h => if a_lvl ≤ fsp.qScNat ip g h then 1 else 0 := by
    intro ip g a_lvl ha_pos
    let u_i : ℝ := pieceMid fsp ip
    have hu_mem : u_i ∈ (fsp.part.piece ip : Set ℝ) := pieceMid_mem fsp ip
    have ha_rpos : (0 : ℝ) < (a_lvl : ℝ) := Nat.cast_pos.mpr ha_pos
    obtain ⟨_eTri, T, Tinv, hTT, hTT', _hdet, hup, hdiag⟩ := pf.mfr.levelTri (eG g) u_i (a_lvl : ℝ) ha_rpos
    let inAct := {p : pf.pres.ιP // (a_lvl : ℝ) ≤ pf.pres.q_pkt p (eG g) u_i}
    let outSym := {k_idx : Fin (2 * pf.m + 1) // (a_lvl : ℝ) ≤
      symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u_i}
    let outRes := {h : pf.pres.ιH // (a_lvl : ℝ) ≤ pf.pres.q_sc h (eG g) u_i}
    let colBlk : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH → Fin (coldNumBlocks pf) :=
      Sum.elim (fun _ => pf.mfr.blockEquiv.symm none) (fun h => pf.mfr.blockEquiv.symm (some h))
    let outBlk : outSym ⊕ outRes → Fin (coldNumBlocks pf) :=
      Sum.elim (fun _ => pf.mfr.blockEquiv.symm none) (fun h => pf.mfr.blockEquiv.symm (some h.1))
    let leadMono : Matrix outSym (Fin (2 * pf.m + 1)) E :=
      if hi : ∃ c₀, FilteredExchange.Inside pf.q.core u_i c₀ then
        Matrix.of fun k_idx col => symPowMat (2 * pf.m) (pf.P_cls (pf.c.cls (eG g, hi.choose))) k_idx.1 col
      else 0
    let E_in : Matrix inAct pf.pres.ιP E := MetricFlag.stdRows (Subtype.val : inAct → pf.pres.ιP)
    let E_out : Matrix (outSym ⊕ outRes) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) E :=
      Matrix.fromBlocks leadMono 0 0 (MetricFlag.stdRows (Subtype.val : outRes → pf.pres.ιH))
    let N_mat : Matrix (outSym ⊕ outRes) (Fin r) E :=
      (T * (E_in * pf.mfr.M)).submatrix id (coldColEquiv pf)
    have hcolBlk_eq : ∀ j : Fin r, colBlk (coldColEquiv pf j) = frameBlockOfCol pf j := fun j => by
      cases h : coldColEquiv pf j with
      | inl _ => simp [colBlk, frameBlockOfCol, blockOfCoord, h]
      | inr _ => simp [colBlk, frameBlockOfCol, blockOfCoord, h]
    have hEM_row : ∀ x : inAct, (E_in * pf.mfr.M).row x = pf.mfr.M.row x.1 := fun x => by
      ext col
      simp only [Matrix.row_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single x.1]
      · simp [E_in, MetricFlag.stdRows]
      · intro y _ hy; simp [E_in, MetricFlag.stdRows, hy.symm]
      · intro h; exact absurd (Finset.mem_univ x.1) h
    have hspan_eq : layerSpace L_tot (frameMarkingSlots fsp (r + r) (ip, g)).order a_lvl =
        Submodule.span E (Set.range N_mat.row) := by
      unfold layerSpace
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro v ⟨i, hi, rfl⟩
        refine Fin.addCases (motive := fun i =>
            a_lvl ≤ (frameMarkingSlots fsp (r + r) (ip, g)).order i →
            (fun j : Fin r => (L_tot i j : E)) ∈ Submodule.span E (Set.range N_mat.row))
          (fun i₀ hi₀ => ?_) (fun j₀ hj₀ => ?_) i hi
        · rw [frameMarkingSlots_order_pkt fsp (r + r) ip g i₀] at hi₀
          have hp_mem : (a_lvl : ℝ) ≤ pf.pres.q_pkt (eP.symm i₀) (eG g) u_i := by
            rw [fsp.hqPkt_on ip g _ u_i hu_mem]; exact_mod_cast hi₀
          let x_in : inAct := ⟨eP.symm i₀, hp_mem⟩
          have hL_eq : (fun j : Fin r => (L_tot (Fin.castAdd (r + r) i₀) j : E)) =
              (a (eP.symm i₀) : E) • ∑ j_out : outSym ⊕ outRes, Tinv x_in j_out • N_mat.row j_out := by
            funext j
            rw [hL_tot_pkt i₀ j, hL_pkt i₀ j, pf.hframe_rows]
            simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
            have hmul : ∑ j_out : outSym ⊕ outRes, Tinv x_in j_out * N_mat.row j_out j =
                (Tinv * (T * (E_in * pf.mfr.M))) x_in (coldColEquiv pf j) := by
              rw [Matrix.mul_apply]; rfl
            rw [hmul, ← Matrix.mul_assoc, hTT', Matrix.one_mul]
            change (a (eP.symm i₀) : E) * pf.mfr.M.row x_in.1 (coldColEquiv pf j) =
              (a (eP.symm i₀) : E) * (E_in * pf.mfr.M).row x_in (coldColEquiv pf j)
            rw [hEM_row x_in]
          rw [hL_eq]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j_out _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j_out, rfl⟩))
        · rw [frameMarkingSlots_order_ext fsp (r + r) (ip, g) j₀] at hj₀
          omega
      · rw [Submodule.span_le]
        rintro v ⟨j_out, rfl⟩
        have hN_eq : N_mat.row j_out =
            ∑ x : inAct, (T j_out x * (a x.1 : E)⁻¹) •
              (fun j : Fin r => (L_tot (Fin.castAdd (r + r) (eP x.1)) j : E)) := by
          funext j
          simp only [Matrix.row_apply, N_mat, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hL_tot_pkt (eP x.1) j, hL_pkt (eP x.1) j, Equiv.symm_apply_apply, pf.hframe_rows]
          have hEM_j : (E_in * pf.mfr.M) x (coldColEquiv pf j) = pf.mfr.M x.1 (coldColEquiv pf j) :=
            congrFun (hEM_row x) (coldColEquiv pf j)
          rw [← Matrix.mul_apply, hEM_j, mul_assoc, inv_mul_cancel_left₀ (ha_coe_ne x.1)]
        rw [hN_eq]
        refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨Fin.castAdd (r + r) (eP x.1), ?_, rfl⟩
        change a_lvl ≤ (frameMarkingSlots fsp (r + r) (ip, g)).order (Fin.castAdd (r + r) (eP x.1))
        rw [frameMarkingSlots_order_pkt fsp (r + r) ip g (eP x.1), Equiv.symm_apply_apply]
        have hx := x.2
        rw [fsp.hqPkt_on ip g x.1 u_i hu_mem] at hx
        exact_mod_cast hx
    have hN_up : ∀ (j_out : outSym ⊕ outRes) (j : Fin r),
        outBlk j_out < frameBlockOfCol pf j → N_mat j_out j = 0 := fun j_out j hlt =>
      hup j_out (coldColEquiv pf j) (by
        change outBlk j_out < colBlk (coldColEquiv pf j)
        rw [hcolBlk_eq j]; exact hlt)
    have hN_block_indep : ∀ (b : Fin (coldNumBlocks pf)) (c : outSym ⊕ outRes → E),
        (∀ j : Fin r, frameBlockOfCol pf j = b →
          ∑ j_out ∈ Finset.univ.filter (fun j_out => outBlk j_out = b), c j_out * N_mat j_out j = 0) →
        ∀ j_out : outSym ⊕ outRes, outBlk j_out = b → c j_out = 0 := by
      intro b c hzero
      cases hb : pf.mfr.blockEquiv b with
      | none =>
        have hb_eq : b = pf.mfr.blockEquiv.symm none := (Equiv.eq_symm_apply _).mpr hb
        subst hb_eq
        by_cases hIn : ∃ c₀, FilteredExchange.Inside pf.q.core u_i c₀
        · let M_sym : Matrix (Fin (2 * pf.m + 1)) (Fin (2 * pf.m + 1)) E :=
            symPowMat (2 * pf.m) (pf.P_cls (pf.c.cls (eG g, hIn.choose)))
          have hP_det : (pf.P_cls (pf.c.cls (eG g, hIn.choose))).det ≠ 0 := by
            rw [pf.hP_cls_eq (eG g) hIn.choose]
            have hd1 : ((markMatEM spec pf.M).map
                ((galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram).symm (eG g))⁻¹.toRingHom).det = 1 := by
              change ((((galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram).symm
                (eG g))⁻¹.toRingHom).mapMatrix (markMatEM spec pf.M)).det = 1
              rw [← RingHom.map_det, markMatEM_det spec pf.M, map_one]
            rw [hd1]; exact one_ne_zero
          have hM_det : M_sym.det ≠ 0 := by
            dsimp only [M_sym]
            rw [symPowMat_det]
            exact pow_ne_zero _ hP_det
          let v_row : Fin (2 * pf.m + 1) → E := fun k_idx =>
            if hk : (a_lvl : ℝ) ≤ symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u_i then
              c (.inl ⟨k_idx, hk⟩)
            else 0
          have hvM : v_row ᵥ* M_sym = 0 := by
            funext col_sym
            simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
            let j_col : Fin r := (coldColEquiv pf).symm (.inl col_sym)
            have hj_blk : frameBlockOfCol pf j_col = pf.mfr.blockEquiv.symm none := by
              simp [j_col, frameBlockOfCol, blockOfCoord]
            have hz := hzero j_col hj_blk
            rw [← hz]
            have hfilt_eq : Finset.univ.filter (fun j_out : outSym ⊕ outRes =>
                outBlk j_out = pf.mfr.blockEquiv.symm none) =
                Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
              ext j_out
              rcases j_out with k_s | h_r
              · simp [outBlk]
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                  Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
                intro heq
                have := pf.mfr.blockEquiv.symm.injective heq
                cases this
            rw [hfilt_eq, Finset.sum_map]
            have hterm : ∀ k_s : outSym, c (.inl k_s) * N_mat (.inl k_s) j_col =
                c (.inl k_s) * M_sym k_s.1 col_sym := fun k_s => by
              congr 1
              dsimp only [N_mat, Matrix.submatrix_apply, id_eq]
              have hdeq : ((fun _ => pf.mfr.blockEquiv.symm none) ⊕ᵥ fun h : outRes => pf.mfr.blockEquiv.symm (some h.1)) (.inl k_s) =
                  ((fun _ => pf.mfr.blockEquiv.symm none) ⊕ᵥ fun h : pf.pres.ιH => pf.mfr.blockEquiv.symm (some h))
                    (coldColEquiv pf j_col) := by
                simp [j_col]
              rw [hdiag (.inl k_s) (coldColEquiv pf j_col) hdeq]
              simp [j_col, dite_eq_left hIn, M_sym]
            simp_rw [Function.Embedding.coeFn_mk, hterm]
            have hite_mul : ∀ k_idx : Fin (2 * pf.m + 1), v_row k_idx * M_sym k_idx col_sym =
                if hk : (a_lvl : ℝ) ≤ symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u_i then
                  c (.inl ⟨k_idx, hk⟩) * M_sym k_idx col_sym
                else 0 := fun k_idx => by
              dsimp only [v_row]; split_ifs <;> simp
            simp_rw [hite_mul]
            exact sum_dite_zero_subtype _ (fun k_s : outSym => c (.inl k_s) * M_sym k_s.1 col_sym)
          have hv0 : v_row = 0 := by
            have h1 := congrArg (· ᵥ* M_sym⁻¹) hvM
            rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M_sym (isUnit_iff_ne_zero.mpr hM_det),
              Matrix.vecMul_one, Matrix.zero_vecMul] at h1
            exact h1
          intro j_out hj_blk
          rcases j_out with k_s | h_r
          · have h2 := congrFun hv0 k_s.1
            simpa [v_row, k_s.2] using h2
          · exfalso; exact (Option.some_ne_none h_r.1) (pf.mfr.blockEquiv.symm.injective hj_blk)
        · intro j_out hj_blk
          rcases j_out with k_s | h_r
          · exfalso
            have h0 : symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_s.1 (eG g) u_i = 0 := by
              unfold symTargetProfile slotProfileOfPieces
              exact Finset.sum_eq_zero fun c₀ _ =>
                Set.indicator_of_notMem (fun hm => hIn ⟨c₀, hm⟩) _
            have hle := k_s.2; rw [h0] at hle; linarith
          · exfalso; exact (Option.some_ne_none h_r.1) (pf.mfr.blockEquiv.symm.injective hj_blk)
      | some h₀ =>
        have hb_eq : b = pf.mfr.blockEquiv.symm (some h₀) := (Equiv.eq_symm_apply _).mpr hb
        subst hb_eq
        intro j_out hj_blk
        rcases j_out with k_s | h_r
        · exfalso; exact (Option.some_ne_none h₀).symm (pf.mfr.blockEquiv.symm.injective hj_blk)
        · have hh_eq : h_r.1 = h₀ := Option.some.inj (pf.mfr.blockEquiv.symm.injective hj_blk)
          let j_col : Fin r := (coldColEquiv pf).symm (.inr h₀)
          have hj_b : frameBlockOfCol pf j_col = pf.mfr.blockEquiv.symm (some h₀) := by
            simp [j_col, frameBlockOfCol, blockOfCoord]
          have hz := hzero j_col hj_b
          rw [Finset.sum_eq_single (.inr h_r)] at hz
          · have hN1 : N_mat (.inr h_r) j_col = 1 := by
              dsimp only [N_mat, Matrix.submatrix_apply, id_eq]
              have hdeq : ((fun _ : outSym => pf.mfr.blockEquiv.symm none) ⊕ᵥ fun h : outRes => pf.mfr.blockEquiv.symm (some h.1)) (.inr h_r) =
                  ((fun _ : Fin (2 * pf.m + 1) => pf.mfr.blockEquiv.symm none) ⊕ᵥ fun h : pf.pres.ιH => pf.mfr.blockEquiv.symm (some h))
                    (coldColEquiv pf j_col) := by
                simp [j_col, hh_eq]
              rw [hdiag (.inr h_r) (coldColEquiv pf j_col) hdeq]
              simp [j_col, MetricFlag.stdRows, hh_eq]
            rwa [hN1, mul_one] at hz
          · intro j' hj' hne
            have hj'_b : outBlk j' = pf.mfr.blockEquiv.symm (some h₀) := (Finset.mem_filter.mp hj').2
            exfalso; apply hne
            rcases j' with k_s' | h_r'
            · exact absurd (pf.mfr.blockEquiv.symm.injective hj'_b) (Option.some_ne_none h₀).symm
            · congr 1; apply Subtype.ext
              exact (Option.some.inj (pf.mfr.blockEquiv.symm.injective hj'_b)).trans hh_eq.symm
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (Sum.inr h_r : outSym ⊕ outRes), hj_blk⟩) hnot
    have hN_li : LinearIndependent E N_mat.row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hne
      push Not at hne
      let actB : Finset (Fin (coldNumBlocks pf)) :=
        Finset.univ.filter fun b => ∃ j_out, outBlk j_out = b ∧ c j_out ≠ 0
      have hact_ne : actB.Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hne
        exact ⟨outBlk j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀, rfl, hj₀⟩⟩
      let b_max := actB.max' hact_ne
      obtain ⟨j₀, hj₀_b, hj₀_ne⟩ := (Finset.mem_filter.mp (Finset.max'_mem actB hact_ne)).2
      have hc0_gt : ∀ j_out, b_max < outBlk j_out → c j_out = 0 := fun j_out hgt => by
        by_contra hnz
        have hmem : outBlk j_out ∈ actB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j_out, rfl, hnz⟩
        exact not_lt_of_ge (Finset.le_max' actB (outBlk j_out) hmem) hgt
      have hzero_b : ∀ j : Fin r, frameBlockOfCol pf j = b_max →
          ∑ j_out ∈ Finset.univ.filter (fun j_out => outBlk j_out = b_max), c j_out * N_mat j_out j = 0 := by
        intro j hj
        have hcj := congrFun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj
        rw [← hcj]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j_out _ hnot => ?_
        have hne_b : outBlk j_out ≠ b_max := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rcases lt_or_gt_of_ne hne_b with hlt | hgt
        · rw [hN_up j_out j (hj.symm ▸ hlt), mul_zero]
        · rw [hc0_gt j_out hgt, zero_mul]
      exact hj₀_ne (hN_block_indep b_max c hzero_b j₀ hj₀_b)
    have hinf_finrank : ∀ (cut b_cut : ℕ),
        (∀ j : Fin r, j.val < cut ↔ (frameBlockOfCol pf j).val < b_cut) →
        Module.finrank E (layerSpace L_tot (frameMarkingSlots fsp (r + r) (ip, g)).order a_lvl ⊓
            prefixSpace E r cut : Submodule E (Fin r → E)) =
          (Finset.univ.filter fun j_out : outSym ⊕ outRes => (outBlk j_out).val < b_cut).card := by
      intro cut b_cut hiff
      let S_lt := Finset.univ.filter fun j_out : outSym ⊕ outRes => (outBlk j_out).val < b_cut
      have hsub_eq : (layerSpace L_tot (frameMarkingSlots fsp (r + r) (ip, g)).order a_lvl ⊓
            prefixSpace E r cut : Submodule E (Fin r → E)) =
          Submodule.span E (Set.range fun x : ↥S_lt => N_mat.row x.1) := by
        rw [hspan_eq]
        refine le_antisymm ?_ ?_
        · intro v ⟨hv_sp, hv_pre⟩
          change v ∈ Submodule.span E (Set.range N_mat.row) at hv_sp
          rw [Submodule.mem_span_range_iff_exists_fun] at hv_sp
          obtain ⟨c, rfl⟩ := hv_sp
          have hc0_ge : ∀ j_out : outSym ⊕ outRes, b_cut ≤ (outBlk j_out).val → c j_out = 0 := by
            by_contra hbad
            push Not at hbad
            let actB : Finset (Fin (coldNumBlocks pf)) :=
              Finset.univ.filter fun b => b_cut ≤ b.val ∧ ∃ j_out, outBlk j_out = b ∧ c j_out ≠ 0
            have hact_ne : actB.Nonempty := by
              obtain ⟨j₀, hj₀_ge, hj₀_ne⟩ := hbad
              exact ⟨outBlk j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_ge, j₀, rfl, hj₀_ne⟩⟩
            let b_max := actB.max' hact_ne
            obtain ⟨hb_ge, j₀, hj₀_b, hj₀_ne⟩ := (Finset.mem_filter.mp (Finset.max'_mem actB hact_ne)).2
            have hc0_gt : ∀ j_out, b_max < outBlk j_out → c j_out = 0 := fun j_out hgt => by
              by_contra hnz
              have hge_out : b_cut ≤ (outBlk j_out).val := le_trans hb_ge (le_of_lt hgt)
              have hmem : outBlk j_out ∈ actB :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge_out, j_out, rfl, hnz⟩
              exact not_lt_of_ge (Finset.le_max' actB (outBlk j_out) hmem) hgt
            have hzero_b : ∀ j : Fin r, frameBlockOfCol pf j = b_max →
                ∑ j_out ∈ Finset.univ.filter (fun j_out => outBlk j_out = b_max), c j_out * N_mat j_out j = 0 := by
              intro j hj
              have hj_ge : cut ≤ j.val := by
                by_contra hlt
                have := (hiff j).mp (not_le.mp hlt)
                rw [hj] at this; omega
              have hvp := hv_pre j hj_ge
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hvp
              rw [← hvp]
              refine Finset.sum_subset (Finset.filter_subset _ _) fun j_out _ hnot => ?_
              have hne_b : outBlk j_out ≠ b_max := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              rcases lt_or_gt_of_ne hne_b with hlt | hgt
              · rw [hN_up j_out j (hj.symm ▸ hlt), mul_zero]
              · rw [hc0_gt j_out hgt, zero_mul]
            exact hj₀_ne (hN_block_indep b_max c hzero_b j₀ hj₀_b)
          have hsum_eq : ∑ j_out : outSym ⊕ outRes, c j_out • N_mat.row j_out =
              ∑ x : ↥S_lt, c x.1 • N_mat.row x.1 := by
            symm
            rw [Finset.sum_coe_sort S_lt (fun j_out => c j_out • N_mat.row j_out)]
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j_out _ hnot => ?_
            have hge : b_cut ≤ (outBlk j_out).val := by
              by_contra hlt
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
            rw [hc0_ge j_out hge, zero_smul]
          rw [hsum_eq]
          exact Submodule.sum_mem _ fun x _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
        · rw [Submodule.span_le]
          rintro v ⟨x, rfl⟩
          refine ⟨Submodule.subset_span ⟨x.1, rfl⟩, fun j hj_ge => ?_⟩
          have hj_bge : b_cut ≤ (frameBlockOfCol pf j).val := by
            by_contra hlt
            have := (hiff j).mpr (not_le.mp hlt)
            omega
          have hout_lt : (outBlk x.1).val < b_cut := (Finset.mem_filter.mp x.2).2
          exact hN_up x.1 j (Fin.lt_def.mpr (lt_of_lt_of_le hout_lt hj_bge))
      rw [hsub_eq]
      change Module.finrank E ↥(Submodule.span E (Set.range (N_mat.row ∘ (Subtype.val : ↥S_lt → outSym ⊕ outRes)))) = S_lt.card
      rw [finrank_span_eq_card (hN_li.comp Subtype.val Subtype.val_injective), Fintype.card_coe]
    let lo := frameBlockStart pf blk
    let hi := frameBlockStart pf blk + frameBlockRank pf blk
    have hlo_le_hi : lo ≤ hi := Nat.le_add_right _ _
    have hhi_le_r : hi ≤ r := frameBlockStart_add_rank_le pf blk
    have hsum_ico :
        (∑ idx : Fin (frameBlockRank pf blk),
          pivotInd L_tot (frameMarkingSlots fsp (r + r) (ip, g)).order a_lvl
            (frameColBlockEquiv pf ⟨blk, idx⟩)) =
        ∑ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j => lo ≤ j.val ∧ j.val < hi),
          pivotInd L_tot (frameMarkingSlots fsp (r + r) (ip, g)).order a_lvl j := by
      refine Finset.sum_bij (fun idx _ => frameColBlockEquiv pf ⟨blk, idx⟩)
        (fun idx _ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, frameColBlockEquiv,
            Equiv.coe_fn_mk, lo, hi]
          exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left idx.isLt _⟩)
        (fun i₁ _ i₂ _ h => by
          have := (frameColBlockEquiv pf).injective h
          exact eq_of_heq (Sigma.mk.inj_iff.mp this).2)
        (fun j hj => by
          obtain ⟨hge, hlt⟩ := (Finset.mem_filter.mp hj).2
          refine ⟨⟨j.val - lo, by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          simp only [frameColBlockEquiv, Equiv.coe_fn_mk, lo]; omega)
        (fun _ _ => rfl)
    rw [hsum_ico, sum_pivotInd_Ico L_tot _ a_lvl hlo_le_hi hhi_le_r]
    have hiff_lo : ∀ j : Fin r, j.val < lo ↔ (frameBlockOfCol pf j).val < blk.val := fun j =>
      (blockOfCoord_coldColEquiv_lt_iff pf blk j).symm
    have hiff_hi : ∀ j : Fin r, j.val < hi ↔ (frameBlockOfCol pf j).val < blk.val + 1 := fun j => by
      by_cases hlast : blk.val + 1 < coldNumBlocks pf
      · let blk' : Fin (coldNumBlocks pf) := ⟨blk.val + 1, hlast⟩
        have hstart_eq : frameBlockStart pf blk' = hi := by
          dsimp only [hi]
          unfold frameBlockStart frameBlockRank
          cases hbe : pf.mfr.blockEquiv blk with
          | none =>
            dsimp only [blk']
            have hsym : blk = frameSymBlockIdx pf := (Equiv.eq_symm_apply _).mpr hbe
            have hval : blk.val = (frameSymBlockIdx pf).val := congrArg Fin.val hsym
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
          | some h₀ =>
            dsimp only [blk']
            have hne : blk ≠ frameSymBlockIdx pf := fun heq => by
              rw [heq, frameSymBlockIdx, Equiv.apply_symm_apply] at hbe; cases hbe
            have hval_ne : blk.val ≠ (frameSymBlockIdx pf).val := fun h => hne (Fin.ext h)
            by_cases hlt : blk.val < (frameSymBlockIdx pf).val
            · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        rw [← hstart_eq]
        exact (blockOfCoord_coldColEquiv_lt_iff pf blk' j).symm
      · have hhi_r : hi = r := by
          dsimp only [hi]
          unfold frameBlockStart frameBlockRank
          have hblk_max : blk.val + 1 = coldNumBlocks pf := by have := blk.isLt; omega
          have hnum : coldNumBlocks pf = Fintype.card pf.pres.ιH + 1 := by
            unfold coldNumBlocks; omega
          have hrank : r = 2 * pf.m + 1 + Fintype.card pf.pres.ιH := rfl
          have hsym_lt : (frameSymBlockIdx pf).val < coldNumBlocks pf := (frameSymBlockIdx pf).isLt
          cases hbe : pf.mfr.blockEquiv blk with
          | none =>
            dsimp only
            have hval : blk.val = (frameSymBlockIdx pf).val := congrArg Fin.val ((Equiv.eq_symm_apply _).mpr hbe)
            rw [ite_eq_left (by omega)]; omega
          | some h₀ =>
            dsimp only
            have hne : blk ≠ frameSymBlockIdx pf := fun heq => by
              rw [heq, frameSymBlockIdx, Equiv.apply_symm_apply] at hbe; cases hbe
            have hval_ne : blk.val ≠ (frameSymBlockIdx pf).val := fun h => hne (Fin.ext h)
            rw [ite_eq_right (by omega)]; omega
        rw [hhi_r]
        have h1 : j.val < r := j.isLt
        have h2 : (frameBlockOfCol pf j).val < blk.val + 1 := by
          have := (frameBlockOfCol pf j).isLt; omega
        simp [h1, h2]
    rw [hinf_finrank hi (blk.val + 1) hiff_hi, hinf_finrank lo blk.val hiff_lo]
    have hcard_diff :
        (Finset.univ.filter fun j_out : outSym ⊕ outRes => (outBlk j_out).val < blk.val + 1).card -
        (Finset.univ.filter fun j_out : outSym ⊕ outRes => (outBlk j_out).val < blk.val).card =
        (Finset.univ.filter fun j_out : outSym ⊕ outRes => outBlk j_out = blk).card := by
      have hdisj : Disjoint
          (Finset.univ.filter fun j_out : outSym ⊕ outRes => (outBlk j_out).val < blk.val)
          (Finset.univ.filter fun j_out : outSym ⊕ outRes => outBlk j_out = blk) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h2] at h1; exact lt_irrefl _ h1
      have hunion :
          (Finset.univ.filter fun j_out : outSym ⊕ outRes => (outBlk j_out).val < blk.val + 1) =
          (Finset.univ.filter fun j_out : outSym ⊕ outRes => (outBlk j_out).val < blk.val) ∪
          (Finset.univ.filter fun j_out : outSym ⊕ outRes => outBlk j_out = blk) := by
        ext j_out; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Fin.ext_iff]; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
    rw [hcard_diff]
    cases hb : pf.mfr.blockEquiv blk with
    | none =>
      have hblk_eq : blk = pf.mfr.blockEquiv.symm none := (Equiv.eq_symm_apply _).mpr hb
      rw [hblk_eq]
      refine Finset.card_bij (fun j_out hj => by
          rcases j_out with k_s | h_r
          · exact k_s.1
          · exfalso
            have := (Finset.mem_filter.mp hj).2
            exact Option.some_ne_none h_r.1 (pf.mfr.blockEquiv.symm.injective this))
        (fun j_out hj => by
          rcases j_out with k_s | h_r
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h2 := k_s.2
            rw [fsp.hqSym_on ip g k_s.1 u_i hu_mem] at h2
            exact_mod_cast h2
          · exfalso
            exact Option.some_ne_none h_r.1 (pf.mfr.blockEquiv.symm.injective (Finset.mem_filter.mp hj).2))
        (fun j₁ hj₁ j₂ hj₂ h => by
          rcases j₁ with k₁ | h₁
          · rcases j₂ with k₂ | h₂
            · exact congrArg Sum.inl (Subtype.ext h)
            · exfalso
              exact Option.some_ne_none h₂.1 (pf.mfr.blockEquiv.symm.injective (Finset.mem_filter.mp hj₂).2)
          · exfalso
            exact Option.some_ne_none h₁.1 (pf.mfr.blockEquiv.symm.injective (Finset.mem_filter.mp hj₁).2))
        (fun k_idx hk => by
          have hk' : (a_lvl : ℝ) ≤
              symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u_i := by
            rw [fsp.hqSym_on ip g k_idx u_i hu_mem]
            exact_mod_cast (Finset.mem_filter.mp hk).2
          exact ⟨.inl ⟨k_idx, hk'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    | some h₀ =>
      have hblk_eq : blk = pf.mfr.blockEquiv.symm (some h₀) := (Equiv.eq_symm_apply _).mpr hb
      rw [hblk_eq]
      dsimp only
      by_cases hle : a_lvl ≤ fsp.qScNat ip g h₀
      · rw [ite_eq_left hle]
        have hmem : (a_lvl : ℝ) ≤ pf.pres.q_sc h₀ (eG g) u_i := by
          rw [fsp.hqSc_on ip g h₀ u_i hu_mem]; exact_mod_cast hle
        have hsing : (Finset.univ.filter fun j_out : outSym ⊕ outRes =>
            outBlk j_out = pf.mfr.blockEquiv.symm (some h₀)) = {.inr ⟨h₀, hmem⟩} := by
          ext j_out
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hj
            rcases j_out with k_s | h_r
            · exfalso; exact (Option.some_ne_none h₀).symm (pf.mfr.blockEquiv.symm.injective hj)
            · congr 1; exact Subtype.ext (Option.some.inj (pf.mfr.blockEquiv.symm.injective hj))
          · rintro rfl; rfl
        rw [hsing, Finset.card_singleton]
      · rw [ite_eq_right hle]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j_out hj => ?_)
        have hj_b := (Finset.mem_filter.mp hj).2
        rcases j_out with k_s | h_r
        · exact (Option.some_ne_none h₀).symm (pf.mfr.blockEquiv.symm.injective hj_b)
        · have hh : h_r.1 = h₀ := Option.some.inj (pf.mfr.blockEquiv.symm.injective hj_b)
          have h2 := h_r.2
          rw [hh, fsp.hqSc_on ip g h₀ u_i hu_mem] at h2
          exact hle (by exact_mod_cast h2)
  -- Step 2: Check `qSymNat ip k_idx ≤ N_leaves` and `qScNat ip g h ≤ N_leaves` using `levelTri` at `N_leaves + 1`!
  have hle_leaves : ∀ (ip : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)),
      (∀ k_idx : Fin (2 * pf.m + 1), fsp.qSymNat ip k_idx ≤ N_leaves) ∧
      (∀ h : pf.pres.ιH, fsp.qScNat ip g h ≤ N_leaves) := by
    intro ip g
    let u_i : ℝ := pieceMid fsp ip
    have hu_mem : u_i ∈ (fsp.part.piece ip : Set ℝ) := pieceMid_mem fsp ip
    obtain ⟨eTri, _, _, _, _, _, _, _⟩ := pf.mfr.levelTri (eG g) u_i ((N_leaves + 1 : ℕ) : ℝ) (by positivity)
    have hin_empty : IsEmpty {p : pf.pres.ιP // ((N_leaves + 1 : ℕ) : ℝ) ≤ pf.pres.q_pkt p (eG g) u_i} :=
      ⟨fun x => by
        have hx := x.2
        rw [fsp.hqPkt_on ip g x.1 u_i hu_mem] at hx
        have hnat : N_leaves + 1 ≤ fsp.qPktNat ip g x.1 := by exact_mod_cast hx
        have hord := (frameMarkingSlots fsp (r + r) (ip, g)).order_le_numLeaves (Fin.castAdd (r + r) (eP x.1))
        rw [frameMarkingSlots_order_pkt fsp (r + r) ip g (eP x.1), Equiv.symm_apply_apply] at hord
        dsimp only [N_leaves] at hnat
        omega⟩
    have hout_empty : IsEmpty ({k_idx : Fin (2 * pf.m + 1) // ((N_leaves + 1 : ℕ) : ℝ) ≤
        symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u_i} ⊕
        {h : pf.pres.ιH // ((N_leaves + 1 : ℕ) : ℝ) ≤ pf.pres.q_sc h (eG g) u_i}) :=
      ⟨fun z => hin_empty.false (eTri z)⟩
    constructor
    · intro k_idx
      by_contra hgt
      have hge : ((N_leaves + 1 : ℕ) : ℝ) ≤
          symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u_i := by
        rw [fsp.hqSym_on ip g k_idx u_i hu_mem]; exact_mod_cast (show N_leaves + 1 ≤ fsp.qSymNat ip k_idx by omega)
      exact hout_empty.false (.inl ⟨k_idx, hge⟩)
    · intro h
      by_contra hgt
      have hge : ((N_leaves + 1 : ℕ) : ℝ) ≤ pf.pres.q_sc h (eG g) u_i := by
        rw [fsp.hqSc_on ip g h u_i hu_mem]; exact_mod_cast (show N_leaves + 1 ≤ fsp.qScNat ip g h by omega)
      exact hout_empty.false (.inr ⟨h, hge⟩)
  -- Step 3: Sum `pivotWidth` over `idx` and swap sums!
  unfold pivotWidth
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  have hinner_sum : ∀ (ip : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)),
      (∑ idx : Fin (frameBlockRank pf blk),
        (frameMarkingSlots fsp (r + r) (ip, g)).band.len *
          ∑ a_lvl ∈ Finset.Icc 1 N_leaves,
            (pivotInd L_tot (frameMarkingSlots fsp (r + r) (ip, g)).order a_lvl
              (frameColBlockEquiv pf ⟨blk, idx⟩) : ℝ)) =
      (fsp.part.piece ip).len *
        match pf.mfr.blockEquiv blk with
        | none => ∑ k_idx : Fin (2 * pf.m + 1), (fsp.qSymNat ip k_idx : ℝ)
        | some h => (fsp.qScNat ip g h : ℝ) := by
    intro ip g
    rw [← Finset.mul_sum, Finset.sum_comm]
    change (fsp.part.piece ip).len * _ = _
    congr 1
    have hnat_sum : ∀ a_lvl ∈ Finset.Icc 1 N_leaves,
        (∑ idx : Fin (frameBlockRank pf blk),
          (pivotInd L_tot (frameMarkingSlots fsp (r + r) (ip, g)).order a_lvl
            (frameColBlockEquiv pf ⟨blk, idx⟩) : ℝ)) =
        ((match pf.mfr.blockEquiv blk with
          | none => (Finset.univ.filter fun k_idx : Fin (2 * pf.m + 1) => a_lvl ≤ fsp.qSymNat ip k_idx).card
          | some h => if a_lvl ≤ fsp.qScNat ip g h then 1 else 0 : ℕ) : ℝ) := fun a_lvl ha => by
      rw [← Nat.cast_sum, hslot_lvl ip g a_lvl (Finset.mem_Icc.mp ha).1]
    rw [Finset.sum_congr rfl hnat_sum, ← Nat.cast_sum]
    cases hb : pf.mfr.blockEquiv blk with
    | none =>
      have hcard_eq : (∑ a_lvl ∈ Finset.Icc 1 N_leaves,
          (Finset.univ.filter fun k_idx : Fin (2 * pf.m + 1) => a_lvl ≤ fsp.qSymNat ip k_idx).card) =
          ∑ k_idx : Fin (2 * pf.m + 1), fsp.qSymNat ip k_idx := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k_idx _ =>
          sum_Icc_decide_le (fsp.qSymNat ip k_idx) N_leaves ((hle_leaves ip g).1 k_idx)
      rw [hcard_eq, Nat.cast_sum]
    | some h =>
      rw [sum_Icc_decide_le (fsp.qScNat ip g h) N_leaves ((hle_leaves ip g).2 h)]
  have hrew : (∑ ip : Fin fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
      ∑ idx : Fin (frameBlockRank pf blk),
        (frameMarkingSlots fsp (r + r) (ip, g)).band.len *
          ∑ a_lvl ∈ Finset.Icc 1 N_leaves,
            (pivotInd L_tot (frameMarkingSlots fsp (r + r) (ip, g)).order a_lvl
              (frameColBlockEquiv pf ⟨blk, idx⟩) : ℝ)) =
      ∑ ip : Fin fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
        (fsp.part.piece ip).len *
          match pf.mfr.blockEquiv blk with
          | none => ∑ k_idx : Fin (2 * pf.m + 1), (fsp.qSymNat ip k_idx : ℝ)
          | some h => (fsp.qScNat ip g h : ℝ) :=
    Finset.sum_congr rfl fun ip _ => Finset.sum_congr rfl fun g _ => hinner_sum ip g
  rw [hrew]
  cases hb : pf.mfr.blockEquiv blk with
  | none =>
    change _ = pf.X.B_sym
    rw [pf.hX_B_sym]
    have hgal_eq : Fintype.card Gal(EM spec.base pf.M / ℚ) = Fintype.card pf.F_data.G :=
      Fintype.card_congr eG.toEquiv
    have hsum_sym : ∀ ip : Fin fsp.N_part,
        ∑ k_idx : Fin (2 * pf.m + 1), (fsp.qSymNat ip k_idx : ℝ) =
          (symRank (2 * pf.m) : ℝ) * (2 * pf.m : ℝ) * (fsp.tNat ip : ℝ) := fun ip => by
      have hsub : ((2 * fsp.tNat ip - fsp.aNat ip : ℕ) : ℝ) =
          2 * (fsp.tNat ip : ℝ) - (fsp.aNat ip : ℝ) := by
        rw [Nat.cast_sub (fsp.haNat_le_2t ip)]; push_cast; rfl
      have hterm : ∀ k_idx : Fin (2 * pf.m + 1), (fsp.qSymNat ip k_idx : ℝ) =
          (pf.m : ℝ) * (2 * (fsp.tNat ip : ℝ) - (fsp.aNat ip : ℝ)) +
            (k_idx.val : ℝ) * (fsp.aNat ip : ℝ) := fun k_idx => by
        rw [fsp.hqSym_eq ip k_idx]; push_cast [hsub]; ring
      have hsum_k : (∑ k_idx : Fin (2 * pf.m + 1), (k_idx.val : ℝ)) =
          (2 * pf.m + 1 : ℝ) * (pf.m : ℝ) := by
        have hrange : (∑ k_idx : Fin (2 * pf.m + 1), k_idx.val) =
            ∑ m' ∈ Finset.range (2 * pf.m + 1), m' :=
          Fin.sum_univ_eq_sum_range id (2 * pf.m + 1)
        rw [← Nat.cast_sum, hrange, Finset.sum_range_id]
        have hdiv : (2 * pf.m + 1) * (2 * pf.m) / 2 = (2 * pf.m + 1) * pf.m := by
          have h1 : (2 * pf.m + 1) * (2 * pf.m) = ((2 * pf.m + 1) * pf.m) * 2 := by ring
          rw [h1, Nat.mul_div_cancel _ (by decide : 0 < 2)]
        have hsub1 : 2 * pf.m + 1 - 1 = 2 * pf.m := by omega
        rw [hsub1, hdiv]; push_cast; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, hsum_k]
      unfold symRank; push_cast; ring
    simp_rw [hsum_sym, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hgal_eq]
    have hpull : (∑ ip : Fin fsp.N_part,
        (Fintype.card pf.F_data.G : ℝ) * ((fsp.part.piece ip).len *
          ((symRank (2 * pf.m) : ℝ) * (2 * pf.m : ℝ) * (fsp.tNat ip : ℝ)))) =
        (Fintype.card pf.F_data.G : ℝ) * (symRank (2 * pf.m) : ℝ) * (2 * pf.m : ℝ) *
          ∑ ip : Fin fsp.N_part, (fsp.part.piece ip).len * (fsp.tNat ip : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ip _ => by ring
    rw [hpull]
    congr 1
    have hB_eq : (Fintype.card pf.F_data.G : ℝ) *
        (B_int (fun u => (SymPresentationResult.traceStep pf.q.core pf.q.trace u : ℂ))).re =
        (Fintype.card pf.F_data.G : ℝ) * ∑ ip : Fin fsp.N_part, (fsp.part.piece ip).len * (fsp.tNat ip : ℝ) := by
      have h1 := B_slot_eq_sum_len fsp.part eG
        (fun _ u => SymPresentationResult.traceStep pf.q.core pf.q.trace u)
        (fun ip _ => (fsp.tNat ip : ℝ)) fsp.hdisj
        (fun ip _ u hu => by rw [congrFun pf.q.trace_eq u, fsp.ht_on ip u hu])
        (fun _ u hu => by rw [congrFun pf.q.trace_eq u, fsp.ht_out u hu, Nat.cast_zero])
      unfold B_slot at h1
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hgal_eq] at h1
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ip _ => by ring
    have hcard_ne : (Fintype.card pf.F_data.G : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact mul_left_cancel₀ hcard_ne hB_eq.symm
  | some h₀ =>
    change _ = pf.X.B_sc h₀
    rw [pf.hX_B_sc h₀]
    rw [B_slot_eq_sum_len fsp.part eG (pf.pres.q_sc h₀)
      (fun ip g => (fsp.qScNat ip g h₀ : ℝ)) fsp.hdisj
      (fun ip g u hu => fsp.hqSc_on ip g h₀ u hu)
      (fun g u hu => fsp.hqSc_out g h₀ u hu)]
    refine Finset.sum_congr rfl fun ip _ => by rw [Finset.mul_sum]

end PivotAndWeightBridge

/-! ## Section 2 · `sphereTerm` Identity -/

section SphereTermBridge

/-- Exact match between OAI's `Width.sphereTerm (EM spec.base pf.M)` and
`D_E pf.F_data / 2 - (1 / 2) * (1 + log (2 * π))` appearing in `presentedFrame_fee_master_le`. -/
theorem sphereTerm_EM_eq {spec : TwoBandSpec} (pf : PresentedFrame spec) :
    OAI.NumberTheory.Beal.Width.sphereTerm (EM spec.base pf.M) =
      D_E pf.F_data / 2 - (1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi)) := by
  unfold OAI.NumberTheory.Beal.Width.sphereTerm OAI.NumberTheory.ABC.logRootDiscriminant
  rw [D_E_adjoinCyclotomic_eq_logRootDiscr spec.base pf.hM_prime pf.hM_odd pf.hM_unram,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

end SphereTermBridge

/-! ## Section 3 · `eq:D5prior` Enlarged-Marker Window, Leaf-Contact, & Prefix `Afford` Bridges -/

section PriorWindowAndPrefixBridge

variable {K : Type} [Field K] [NumberField K]

/-- Splitting `enlargeBand ε D` into lower margin `[exp (-ε) * lo, lo)`, nominal `D`, and upper
margin `[hi, exp ε * hi)` shows reading a pure window on `enlargeBand ε D` over `D` costs at most
`w.cut.I.mass * (2 * ε * H)`. -/
theorem enlargeBand_split_afford [Profiles] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (w : Win K A) (hw_cut : w.cut.J = w.cut.I)
    (D : Band) {ε H : ℝ} (hε : 0 < ε) (hH : 0 ≤ H) :
    Afford (A := fun _ => A)
      (w.read L (enlargeBand ε hε.le D) H 0)
      (w.read L D H 0)
      (w.cut.I.mass * (2 * ε * H)) := by
  let D_lo : Band := ⟨Real.exp (-ε) * D.lo, D.lo, mul_pos (Real.exp_pos _) D.pos, by
    have hlt : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)
    nlinarith [D.pos]⟩
  let D_hi : Band := ⟨D.hi, Real.exp ε * D.hi, D.hi_pos, by
    have hgt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    nlinarith [D.hi_pos]⟩
  have hD_lo_len : D_lo.len = ε := by
    unfold Band.len D_lo
    dsimp only
    rw [mul_comm (Real.exp (-ε)) D.lo, div_mul_eq_div_div, div_self D.pos.ne', one_div,
      ← Real.exp_neg, neg_neg, Real.log_exp]
  have hD_hi_len : D_hi.len = ε := by
    unfold Band.len D_hi
    dsimp only
    rw [mul_div_cancel_right₀ _ D.hi_pos.ne', Real.log_exp]
  have hcover : w.read L (enlargeBand ε hε.le D) H 0 ≤
      w.read L D H 0 ⊔ (w.read L D_lo H 0 ⊔ w.read L D_hi H 0) := by
    rw [Read.le_iff]
    intro W z hsees
    have h0 : W.Sees (w.read L D H 0) z := (Read.le_iff.mp le_sup_left) W z hsees
    have h1 : W.Sees (w.read L D_lo H 0) z := (Read.le_iff.mp (le_sup_left.trans le_sup_right)) W z hsees
    have h2 : W.Sees (w.read L D_hi H 0) z := (Read.le_iff.mp (le_sup_right.trans le_sup_right)) W z hsees
    rw [Win.sees_read] at h0 h1 h2 ⊢
    refine ⟨h0.1, ?_⟩
    let parts : Fin 3 → Band := ![D, D_lo, D_hi]
    refine ScaledModel.RealizesProfile.of_cover (s := Finset.univ)
      (f := fun i : Fin 3 => (parts i).lid 0 H 0)
      (fun i _ => by fin_cases i; exact h0.2; exact h1.2; exact h2.2)
      (fun i _ => ((parts i).window_lid 0 H 0).toRadial)
      (((enlargeBand ε hε.le D).window_lid 0 H 0).toRadial) fun r _ => ?_
    have hlid_eq : ∀ (B : Band), B.lid 0 H 0 r = if r ∈ B then max 0 H else 0 := fun B => by
      simp [Band.lid]
    rw [hlid_eq (enlargeBand ε hε.le D)]
    by_cases hr : r ∈ enlargeBand ε hε.le D
    · rw [ite_eq_left hr]
      have hr_lo : Real.exp (-ε) * D.lo ≤ r := hr.1
      have hr_hi : r < Real.exp ε * D.hi := hr.2
      by_cases hlt1 : r < D.lo
      · refine ⟨1, Finset.mem_univ _, ?_⟩
        rw [hlid_eq (parts 1), ite_eq_left (show r ∈ parts 1 from ⟨hr_lo, hlt1⟩)]
      · push Not at hlt1
        by_cases hlt2 : r < D.hi
        · refine ⟨0, Finset.mem_univ _, ?_⟩
          rw [hlid_eq (parts 0), ite_eq_left (show r ∈ parts 0 from ⟨hlt1, hlt2⟩)]
        · push Not at hlt2
          refine ⟨2, Finset.mem_univ _, ?_⟩
          rw [hlid_eq (parts 2), ite_eq_left (show r ∈ parts 2 from ⟨hlt2, hr_hi⟩)]
    · rw [ite_eq_right hr]
      refine ⟨0, Finset.mem_univ _, ?_⟩
      rw [hlid_eq (parts 0)]
      split_ifs
      · exact le_max_left 0 H
      · exact le_rfl
  have hlo_ub : Afford (A := fun _ => A) (w.read L D_lo H 0) ⊥ (w.cut.I.mass * (ε * H)) := by
    unfold Afford
    have h := Win.read_ub_bot L w (D := D_lo) hH le_rfl
    simpa only [hw_cut, hD_lo_len, zero_mul, add_zero] using h
  have hhi_ub : Afford (A := fun _ => A) (w.read L D_hi H 0) ⊥ (w.cut.I.mass * (ε * H)) := by
    unfold Afford
    have h := Win.read_ub_bot L w (D := D_hi) hH le_rfl
    simpa only [hw_cut, hD_hi_len, zero_mul, add_zero] using h
  have hboth : Afford (A := fun _ => A) (w.read L D_lo H 0 ⊔ w.read L D_hi H 0) ⊥
      (w.cut.I.mass * (2 * ε * H)) := by
    have h := hlo_ub.sup hhi_ub
    have heq : w.cut.I.mass * (ε * H) + w.cut.I.mass * (ε * H) = w.cut.I.mass * (2 * ε * H) := by ring
    rw [sup_idem, ← map_add, heq] at h
    exact h
  have hstep : Afford (A := fun _ => A)
      (w.read L D H 0 ⊔ (w.read L D_lo H 0 ⊔ w.read L D_hi H 0))
      (w.read L D H 0) (w.cut.I.mass * (2 * ε * H)) := by
    unfold Afford
    simpa only [sup_bot_eq] using hboth.sup_left (w.read L D H 0)
  exact hstep.mono hcover le_rfl

private lemma leaf_realizes_of_jet [IsGalois ℚ K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    {Pr : Prism v.resPrime K} {b : Budget v.resPrime} {T_f : Frame L.series Pr b}
    (hReady : Ready T_f) {sec : Sector} {W : World L.series} {m : ℕ} (hm : m ≤ b.shifts)
    (g : Gal(K/ℚ)) (st : Strip b) {x : W.Val (fun _ => 𝓞 K)}
    (hxt : W.Typed sec x) (hxf : W.At 0 x)
    (hJ : W.Has ((T_f.jet sec (m, emb v g⁻¹) 1 st).pull T_f.lit).raw
      (fun i w => modO (v.resPrime.val ^ b.n) (x i w))) :
    L.RealizesProfile W (.full sec) (fun r => st (r / freq v κ m))
      (fun i w => runAut g (x i w)) := by
  have hsup : W.Supplies (.full sec) (T_f.jet sec (m, emb v g⁻¹) 1 st) (T_f.push W x) := by
    rw [World.supplies_full]
    exact (BProbe.has_pull.mp hJ).2.congr (Eventually.of_forall fun _ => funext fun _ => rfl)
  have hreal := (hReady.iff_realizesProfile (c := .full sec) hm hxt hxf).mp hsup
  refine hreal.congr (Eventually.of_forall fun _ => funext fun _ => ?_)
  change (g⁻¹)⁻¹ • x _ _ = runAut g (x _ _)
  rw [inv_inv]
  exact Subtype.ext rfl

private lemma prior_leaf_markers_nom_le_gen [Profiles] [IsGalois ℚ K]
    (v : FinPlace K) {κ : ℝ} (hκ : 0 < κ) (L : ScaledModel v κ) [L.WindowLaws]
    {Pr : Prism v.resPrime K} (b : Budget v.resPrime)
    (T_f : Frame L.series Pr b) (hReady : Ready T_f)
    (lit : ∀ i : L.ι, ModO K (v.resPrime.val ^ b.n) →+ T_f.X i)
    (hlit : lit = T_f.lit)
    {N_part K_p S_max : ℕ} (piece : Fin N_part → Band)
    (dLeaf : Fin N_part → Gal(K/ℚ) → ℕ)
    {D₀ : Band} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin N_part))
    (hD_union : (⋃ m ∈ (Finset.univ : Finset (Fin K_p)), (D_k m : Set ℝ)) = (D₀ : Set ℝ))
    (hpieceAt_cover : ∀ (i : Fin N_part) (u : ℝ), u ∈ (piece i : Set ℝ) →
      ∃ (m : Fin K_p) (s : Fin (S_max + 1)),
        pieceAt m s = some i ∧ u ∈ ((D_k m).scale ((v.resPrime.val : ℝ) ^ s.val)
          (pow_pos (by exact_mod_cast v.resPrime.property.pos) _) : Set ℝ))
    {c_l : ℝ} (hc_l : 0 < c_l)
    (req_k : Fin K_p → LocalReq v.resPrime K (Fin (S_max + 1) × Gal(K/ℚ)) 1)
    (hreq_slot : ∀ m s g, (req_k m).slot (s, g) = (s.val, emb v g⁻¹))
    (hreq_order : ∀ m s g, (req_k m).order (s, g) = (pieceAt m s).elim 0 (fun i => dLeaf i g))
    {H : ℝ} (hH : 0 < H)
    (hle_H : (D₀.scale c_l hc_l).hi * H ≤ b.energy)
    (hsh : ∀ m : Fin K_p, ∀ a : Fin (S_max + 1) × Gal(K/ℚ),
      0 < (req_k m).order a → ((req_k m).slot a).1 ≤ b.shifts)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {sec : Sector}
    (x : X → 𝓞 K) (hx : A.Typed sec x) :
    let D_k_c : Fin K_p → Band := fun m => (D_k m).scale c_l hc_l
    let J_p : BProbe L.series sec (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun m : Fin K_p =>
        (Finset.univ.filter fun a => 0 < (req_k m).order a).sup fun a =>
          (T_f.jet sec ((req_k m).slot a) ((req_k m).order a)
            (Strip.rect b (D_k_c m) H)).pull lit
    let J : BProbe L.series sec (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      J_p.pull (down dvd_rfl)
    let active := Finset.univ.filter fun u : Fin N_part × Gal(K/ℚ) =>
      dLeaf u.1 u.2 = 1
    (active.sup fun u =>
      (Win.marker sec (fun w => (runAut u.2) (x w))
        (fun _ _ h => congrArg (runAut u.2) (hx h))).read L
        (((piece u.1).scale κ hκ).scale c_l hc_l) H 0) ≤
      J.raw.read (A := fun _ => A) (fun _ y => modO (v.resPrime.val ^ b.n) (x y)) := by
  subst hlit
  intro D_k_c J_p J active
  let D₀_c : Band := D₀.scale c_l hc_l
  have hg_x : ∀ᶠ _ : L.ι in L.U, A.Typed sec (fun y => modO (v.resPrime.val ^ b.n) (x y)) :=
    Eventually.of_forall fun _ => hx.post (modO (v.resPrime.val ^ b.n))
  refine Finset.sup_le fun u hu => ?_
  have hu1 : dLeaf u.1 u.2 = 1 := (Finset.mem_filter.mp hu).2
  rw [Read.le_iff]
  intro W z hsees
  rw [World.sees_read hg_x] at hsees
  rw [Win.sees_read]
  refine ⟨hsees.1, ?_⟩
  let B_u : Band := ((piece u.1).scale κ hκ).scale c_l hc_l
  have hxt : W.Typed sec (fun i w => x (z i w)) :=
    hsees.1.typed (Eventually.of_forall fun _ => hx)
  have hxf : W.At 0 (fun i w => x (z i w)) :=
    hsees.1.zero.map (fun _ y => x y)
  let S_tiles : Finset (Fin K_p × Fin (S_max + 1)) :=
    Finset.univ.filter fun ms => pieceAt ms.1 ms.2 = some u.1
  have hB_lid : B_u.lid 0 H 0 = B_u.up 0 H := by
    funext r; unfold Band.lid Band.up rise; simp
  rw [hB_lid]
  refine ScaledModel.RealizesProfile.of_cover (s := S_tiles)
    (f := fun ms r => Strip.rect b (D_k_c ms.1) H (r / freq v κ ms.2.val))
    (fun ms hms => ?_)
    (fun ms _ => (scaled_win hκ ms.2.val (Strip.rect b (D_k_c ms.1) H)).toRadial)
    (B_u.window_up 0 H).toRadial fun r _ => ?_
  · have hEq : pieceAt ms.1 ms.2 = some u.1 := (Finset.mem_filter.mp hms).2
    have hord_eq : (req_k ms.1).order (ms.2, u.2) = 1 := by
      rw [hreq_order, hEq]; exact hu1
    have hslot_eq : (req_k ms.1).slot (ms.2, u.2) = (ms.2.val, emb v u.2⁻¹) := hreq_slot ms.1 ms.2 u.2
    have hord_pos : 0 < (req_k ms.1).order (ms.2, u.2) := by omega
    have hsh_le : ms.2.val ≤ b.shifts := by
      have h1 := hsh ms.1 (ms.2, u.2) hord_pos
      rwa [hslot_eq] at h1
    have hpull : W.Has J_p.raw (fun i w => modO (v.resPrime.val ^ b.n) (x (z i w))) := by
      have h2 := (BProbe.has_pull.mp hsees.2).2
      refine h2.congr (Eventually.of_forall fun _ => funext fun _ => ?_)
      exact reduce_modO dvd_rfl _
    have hle_m : ((Finset.univ.filter fun a => 0 < (req_k ms.1).order a).sup fun a =>
        (T_f.jet sec ((req_k ms.1).slot a) ((req_k ms.1).order a)
          (Strip.rect b (D_k_c ms.1) H)).pull T_f.lit) ≤ J_p :=
      Finset.le_sup (f := fun m : Fin K_p =>
        (Finset.univ.filter fun a => 0 < (req_k m).order a).sup fun a =>
          (T_f.jet sec ((req_k m).slot a) ((req_k m).order a)
            (Strip.rect b (D_k_c m) H)).pull T_f.lit)
        (Finset.mem_univ ms.1)
    have hle_a : ((T_f.jet sec ((req_k ms.1).slot (ms.2, u.2)) ((req_k ms.1).order (ms.2, u.2))
        (Strip.rect b (D_k_c ms.1) H)).pull T_f.lit) ≤ J_p :=
      (Finset.le_sup (f := fun a =>
        (T_f.jet sec ((req_k ms.1).slot a) ((req_k ms.1).order a)
          (Strip.rect b (D_k_c ms.1) H)).pull T_f.lit)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord_pos⟩)).trans hle_m
    have hJ_has : W.Has ((T_f.jet sec (ms.2.val, emb v u.2⁻¹) 1
        (Strip.rect b (D_k_c ms.1) H)).pull T_f.lit).raw
        (fun i w => modO (v.resPrime.val ^ b.n) (x (z i w))) := by
      have h3 := hpull.mono hle_a
      rwa [hslot_eq, hord_eq] at h3
    exact leaf_realizes_of_jet L hReady hsh_le u.2 (Strip.rect b (D_k_c ms.1) H) hxt hxf hJ_has
  · by_cases hr : r ∈ B_u
    · have hr1 : r / (κ * c_l) ∈ (piece u.1 : Set ℝ) := by
        have h1 := (Band.mem_scale ..).mp hr
        have h2 := (Band.mem_scale ..).mp h1
        rwa [div_div, mul_comm c_l κ] at h2
      obtain ⟨m, s, hEq, hms_mem⟩ := hpieceAt_cover u.1 (r / (κ * c_l)) hr1
      refine ⟨(m, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩, ?_⟩
      have hmem_Dkc : r / freq v κ s.val ∈ D_k_c m := by
        have hp_pos : (0 : ℝ) < (v.resPrime.val : ℝ) ^ s.val :=
          pow_pos (by exact_mod_cast v.resPrime.property.pos) _
        have h1 := (Band.mem_scale ..).mp hms_mem
        rw [Band.mem_scale]
        have heq_r : r / freq v κ s.val / c_l = r / (κ * c_l) / (v.resPrime.val : ℝ) ^ s.val := by
          unfold freq; field_simp [hκ.ne', hc_l.ne', hp_pos.ne']
        rwa [heq_r]
      have hflat : (Strip.rect b (D_k_c m) H).Flat (D_k_c m) H :=
        Strip.rect_flat hH.le (by
          have hhi : (D_k_c m).hi ≤ D₀_c.hi := by
            have hsub : (D_k m : Set ℝ) ⊆ (D₀ : Set ℝ) := by
              rw [← hD_union]
              intro y hy
              exact Set.mem_biUnion (Finset.mem_univ m) hy
            have hle : (D_k m).hi ≤ D₀.hi := by
              by_contra hgt
              push Not at hgt
              have hmid : (max D₀.hi (D_k m).lo + (D_k m).hi) / 2 ∈ (D_k m : Set ℝ) := by
                constructor
                · have := (D_k m).lt; linarith [le_max_right D₀.hi (D_k m).lo]
                · have := (D_k m).lt; linarith [max_lt hgt (D_k m).lt]
              have hnot : (max D₀.hi (D_k m).lo + (D_k m).hi) / 2 ∉ (D₀ : Set ℝ) := fun hm => by
                linarith [hm.2, le_max_left D₀.hi (D_k m).lo]
              exact hnot (hsub hmid)
            exact mul_le_mul_of_nonneg_left hle hc_l.le
          exact (mul_le_mul_of_nonneg_right hhi hH.le).trans hle_H)
      rw [B_u.up_of_mem _ _ hr, max_eq_right hH.le, hflat.of_mem hmem_Dkc]
    · obtain ⟨m, s, hEq, _⟩ := hpieceAt_cover u.1 (piece u.1).lo (piece u.1).lo_mem
      refine ⟨(m, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩, ?_⟩
      rw [B_u.up_of_notMem _ _ hr]
      exact (Strip.rect b (D_k_c m) H).nonneg _

private lemma prior_leaf_markers_enlarge_afford_gen [Profiles]
    (v : FinPlace K) {κ : ℝ} (hκ : 0 < κ) (L : ScaledModel v κ) [L.WindowLaws]
    {N_part : ℕ} (piece : Fin N_part → Band) (dLeaf : Fin N_part → Gal(K/ℚ) → ℕ)
    {c_l ε H : ℝ} (hc_l : 0 < c_l) (hε : 0 < ε) (hH : 0 ≤ H)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {sec : Sector}
    (x : X → 𝓞 K) (hx : A.Typed sec x) :
    let active := Finset.univ.filter fun u : Fin N_part × Gal(K/ℚ) =>
      dLeaf u.1 u.2 = 1
    let R_en : Read L.series (fun _ => A) :=
      active.sup fun u =>
        (Win.marker sec (fun w => (runAut u.2) (x w))
          (fun _ _ h => congrArg (runAut u.2) (hx h))).read L
          (enlargeBand ε hε.le (((piece u.1).scale κ hκ).scale c_l hc_l)) H 0
    let R_nom : Read L.series (fun _ => A) :=
      active.sup fun u =>
        (Win.marker sec (fun w => (runAut u.2) (x w))
          (fun _ _ h => congrArg (runAut u.2) (hx h))).read L
          (((piece u.1).scale κ hκ).scale c_l hc_l) H 0
    Afford (A := fun _ => A) R_en R_nom (sec.mass * (2 * ε * H * (active.card : ℝ))) := by
  intro active R_en R_nom
  let f_en (u₀ : Fin N_part × Gal(K/ℚ)) : Read L.series (fun _ => A) :=
    (Win.marker sec (fun w => (runAut u₀.2) (x w))
      (fun _ _ h => congrArg (runAut u₀.2) (hx h))).read L
      (enlargeBand ε hε.le (((piece u₀.1).scale κ hκ).scale c_l hc_l)) H 0
  let f_nom (u₀ : Fin N_part × Gal(K/ℚ)) : Read L.series (fun _ => A) :=
    (Win.marker sec (fun w => (runAut u₀.2) (x w))
      (fun _ _ h => congrArg (runAut u₀.2) (hx h))).read L
      (((piece u₀.1).scale κ hκ).scale c_l hc_l) H 0
  have hstep : ∀ s : Finset (Fin N_part × Gal(K/ℚ)),
      s ⊆ active → Afford (A := fun _ => A) (s.sup f_en) R_nom
        (sec.mass * (2 * ε * H * (s.card : ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sup_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
      unfold Afford
      rw [map_zero]
      exact Read.ub_zero bot_le
    | @insert u s hu ih =>
      intro hsub
      have hu_mem : u ∈ active := hsub (Finset.mem_insert_self u s)
      have hs_sub : s ⊆ active := (Finset.subset_insert u s).trans hsub
      have h1 : Afford (A := fun _ => A) (f_en u) R_nom (sec.mass * (2 * ε * H)) :=
        (enlargeBand_split_afford L
          (Win.marker sec (fun w => (runAut u.2) (x w))
            (fun _ _ h => congrArg (runAut u.2) (hx h)))
          rfl (((piece u.1).scale κ hκ).scale c_l hc_l) hε hH).mono le_rfl
          (Finset.le_sup (f := f_nom) hu_mem)
      have h2 := ih hs_sub
      have hsup := h1.sup h2
      rw [sup_idem, ← map_add] at hsup
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one]
      have heq : sec.mass * (2 * ε * H) + sec.mass * (2 * ε * H * (s.card : ℝ)) =
          sec.mass * (2 * ε * H * ((s.card : ℝ) + 1)) := by ring
      rwa [heq] at hsup
  exact hstep active (Finset.Subset.refl active)

private lemma prior_leaf_markers_afford_gen [Profiles] [IsGalois ℚ K]
    (v : FinPlace K) {κ : ℝ} (hκ : 0 < κ) (L : ScaledModel v κ) [L.WindowLaws]
    (b : Budget v.resPrime)
    {N_part K_p S_max : ℕ} (piece : Fin N_part → Band)
    (dLeaf : Fin N_part → Gal(K/ℚ) → ℕ)
    {D₀ : Band} (hD₀ : Period v.resPrime D₀) (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin N_part))
    [LinearOrder (Fin (S_max + 1) × Gal(K/ℚ))]
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ m ∈ (Finset.univ : Finset (Fin K_p)), (D_k m : Set ℝ)) = (D₀ : Set ℝ))
    (hpieceAt_cover : ∀ (i : Fin N_part) (u : ℝ), u ∈ (piece i : Set ℝ) →
      ∃ (m : Fin K_p) (s : Fin (S_max + 1)),
        pieceAt m s = some i ∧ u ∈ ((D_k m).scale ((v.resPrime.val : ℝ) ^ s.val)
          (pow_pos (by exact_mod_cast v.resPrime.property.pos) _) : Set ℝ))
    {c_l : ℝ} (hc_l : 0 < c_l)
    (req_k : Fin K_p → LocalReq v.resPrime K (Fin (S_max + 1) × Gal(K/ℚ)) 1)
    (hreq_slot : ∀ m s g, (req_k m).slot (s, g) = (s.val, emb v g⁻¹))
    (hreq_order : ∀ m s g, (req_k m).order (s, g) = (pieceAt m s).elim 0 (fun i => dLeaf i g))
    (hreq_indep : ∀ m, (req_k m).Indep)
    (hreq_row : ∀ m a, (req_k m).row a 0 = 1)
    {B_val C_val ε H : ℝ} (hε : 0 < ε) (hH : 0 < H)
    (hle_H : (D₀.scale c_l hc_l).hi * H ≤ b.energy)
    (hprec : ∀ m : Fin K_p, ∀ a : Fin (S_max + 1) × Gal(K/ℚ),
      0 < (req_k m).order a →
      ((req_k m).slot a).1 ≤ b.shifts ∧
      2 * (req_k m).order a ≤ b.n ∧
      ∃ n' : ℕ, (req_k m).order a + n' - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((req_k m).slot a).1 *
          (((D_k m).scale c_l hc_l).hi * H) ≤ (n' : ℝ) * Real.log v.resPrime.val)
    (hstab : ∀ m : Fin K_p,
      pairContactSum (p := v.resPrime) (K := K) (req_k m).slot
        (fun a => ((req_k m).order a : ℝ)) < ((D_k m).scale c_l hc_l).lo * H)
    (hB_eq : (∑ m : Fin K_p, (totalOrder (req_k m) : ℝ) * ((D_k m).scale c_l hc_l).len) = B_val)
    (hC_eq : (∑ m : Fin K_p, ((D_k m).scale c_l hc_l).width *
      pairContactSum (p := v.resPrime) (K := K) (req_k m).slot
        (fun a => ((req_k m).order a : ℝ))) = C_val)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {sec : Sector}
    (x : X → 𝓞 K) (hx : A.Typed sec x) :
    let active := Finset.univ.filter fun u : Fin N_part × Gal(K/ℚ) =>
      dLeaf u.1 u.2 = 1
    let R_en : Read L.series (fun _ => A) :=
      active.sup fun u =>
        (Win.marker sec (fun w => (runAut u.2) (x w))
          (fun _ _ h => congrArg (runAut u.2) (hx h))).read L
          (enlargeBand ε hε.le (((piece u.1).scale κ hκ).scale c_l hc_l)) H 0
    Afford (A := fun _ => A) R_en ⊥
      (sec.mass * (H * B_val - C_val + 2 * ε * H * (active.card : ℝ))) := by
  intro active R_en
  let D₀_c : Band := D₀.scale c_l hc_l
  let D_k_c : Fin K_p → Band := fun m => (D_k m).scale c_l hc_l
  let J_p : BProbe L.series sec (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
    Finset.univ.sup fun m : Fin K_p =>
      (Finset.univ.filter fun a => 0 < (req_k m).order a).sup fun a =>
        ((buildFrame L b hκ).jet sec ((req_k m).slot a) ((req_k m).order a)
          (Strip.rect b (D_k_c m) H)).pull (fun i => (Build.lit L b i).toAddMonoidHom)
  let J : BProbe L.series sec (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
    J_p.pull (down dvd_rfl)
  let g_x : ∀ _ : L.ι, X → ModO K (v.resPrime.val ^ b.n) :=
    fun _ y => modO (v.resPrime.val ^ b.n) (x y)
  have hg_x : ∀ᶠ _ : L.ι in L.U, A.Typed sec (g_x ‹_›) :=
    Eventually.of_forall fun _ => hx.post (modO (v.resPrime.val ^ b.n))
  have hD_union_c : (⋃ m ∈ (Finset.univ : Finset (Fin K_p)), (D_k_c m : Set ℝ)) = (D₀_c : Set ℝ) := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using
      scale_iUnion_eq (by simpa only [Finset.mem_univ, Set.iUnion_true] using hD_union) hc_l
  have hJ_aff : Afford (A := fun _ => A) (J.raw.read g_x) ⊥ (sec.mass * (H * B_val - C_val)) := by
    have h1 := prior_J_afford L hκ b sec (period_scale hD₀ hc_l) D_k_c
      (scale_pairwise_disjoint hD_disj hc_l) hD_union_c
      req_k hreq_indep hreq_row (v.resPrime.val ^ b.n) dvd_rfl
      hH hle_H hprec hstab hg_x
    refine h1.weaken (le_of_eq ?_)
    rw [hB_eq, hC_eq]
  have hnom_le :=
    prior_leaf_markers_nom_le_gen v hκ L b (buildFrame L b hκ)
      ⟨hκ, TwoBand.Jets.buildFrame_realized L b hκ⟩ (fun i => (Build.lit L b i).toAddMonoidHom) rfl
      piece dLeaf D_k pieceAt hD_union hpieceAt_cover hc_l req_k hreq_slot hreq_order
      hH hle_H (fun m a ha => (hprec m a ha).1) x hx
  have hup_en :=
    prior_leaf_markers_enlarge_afford_gen v hκ L piece dLeaf hc_l hε hH.le x hx
  refine (hup_en.trans (hJ_aff.mono hnom_le le_rfl)).weaken (le_of_eq ?_)
  ring

/-- **Master `eq:D5prior` Leaf-Marker `Afford` Bound (`prior_leaf_markers_afford`):**
at any finite place `v` and positive scale `κ > 0`, reading all enlarged leaf markers for leaf
`(j, l)` on `x : X → 𝓞 (EM spec.base pf.M)` from `⊥` in lab `L : ScaledModel v κ` costs at most
`sec.mass * (H * B_slot (d_leaf j l) - C_v(d_leaf j l) / c_l + 2 * ε * H * active_count)`! -/
theorem prior_leaf_markers_afford [Profiles] {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M))
    {κ : ℝ} (hκ : 0 < κ) (L : ScaledModel v κ) [L.WindowLaws]
    (b : Budget v.resPrime)
    {D₀ : Band} (hD₀ : Period v.resPrime D₀)
    {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    [LinearOrder (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ))]
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ m ∈ (Finset.univ : Finset (Fin K_p)), (D_k m : Set ℝ)) = (D₀ : Set ℝ))
    (hpieceAt_cover : ∀ (i : Fin fsp.N_part) (u : ℝ), u ∈ (fsp.part.piece i : Set ℝ) →
      ∃ (m : Fin K_p) (s : Fin (S_max + 1)),
        pieceAt m s = some i ∧ u ∈ ((D_k m).scale ((v.resPrime.val : ℝ) ^ s.val)
          (pow_pos (by exact_mod_cast v.resPrime.property.pos) _) : Set ℝ))
    (hfold_len : ∀ f : Fin fsp.N_part → ℝ,
      ∑ m : Fin K_p, (D_k m).len * ∑ s : Fin (S_max + 1), (pieceAt m s).elim 0 f =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).len * f i)
    (hcontact_eq : ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves),
      ∑ m : Fin K_p, (D_k m).width *
          pairContactSum (p := v.resPrime) (K := EM spec.base pf.M)
            (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).slot
            (fun a => ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).order a : ℝ)) =
        (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
          (fun g u => (pf.pres.d_leaf j l g u : ℂ))
          (fun g u => (pf.pres.d_leaf j l g u : ℂ))).re)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves)
    {ε H : ℝ} (hε : 0 < ε) (hH : 0 < H)
    (hle_H : (D₀.scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).hi * H ≤ b.energy)
    (hprec : ∀ m : Fin K_p, ∀ a : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ),
      0 < (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).order a →
      ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).slot a).1 ≤ b.shifts ∧
      2 * (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).order a ≤ b.n ∧
      ∃ n' : ℕ, (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).order a + n' - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).slot a).1 *
          (((D_k m).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).hi * H) ≤
          (n' : ℝ) * Real.log v.resPrime.val)
    (hstab : ∀ m : Fin K_p,
      pairContactSum (p := v.resPrime) (K := EM spec.base pf.M)
        (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).slot
        (fun a => ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).order a : ℝ)) <
        ((D_k m).scale (pf.pres.D.leafShare l) (pf.pres.D.leafShare_pos l)).lo * H)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {sec : Sector}
    (x : X → 𝓞 (EM spec.base pf.M)) (hx : A.Typed sec x) :
    let c_l := pf.pres.D.leafShare l
    let hc_l := pf.pres.D.leafShare_pos l
    let active := Finset.univ.filter fun u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) =>
      fsp.dLeafNat u.1 u.2 j l = 1
    let R_en : Read L.series (fun _ => A) :=
      active.sup fun u =>
        (Win.marker sec (fun w => (runAut u.2) (x w))
          (fun _ _ h => congrArg (runAut u.2) (hx h))).read L
          (enlargeBand ε hε.le (((fsp.part.piece u.1).scale κ hκ).scale c_l hc_l)) H 0
    Afford (A := fun _ => A) R_en ⊥
      (sec.mass * (H * B_slot pf.F_data (pf.pres.d_leaf j l) -
        (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
          (fun g u => (pf.pres.d_leaf j l g u : ℂ))
          (fun g u => (pf.pres.d_leaf j l g u : ℂ))).re / c_l +
        2 * ε * H * (active.card : ℝ))) := by
  intro c_l hc_l active R_en
  have hcontact_c :
      (∑ m : Fin K_p, ((D_k m).scale c_l hc_l).width *
        pairContactSum (p := v.resPrime) (K := EM spec.base pf.M)
          (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).slot
          (fun a => ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).order a : ℝ))) =
      (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
        (fun g u => (pf.pres.d_leaf j l g u : ℂ))
        (fun g u => (pf.pres.d_leaf j l g u : ℂ))).re / c_l := by
    have hterm : ∀ m : Fin K_p, ((D_k m).scale c_l hc_l).width *
        pairContactSum (p := v.resPrime) (K := EM spec.base pf.M)
          (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).slot
          (fun a => ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).order a : ℝ)) =
        ((D_k m).width * pairContactSum (p := v.resPrime) (K := EM spec.base pf.M)
          (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).slot
          (fun a => ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m).order a : ℝ))) / c_l :=
      fun m => by rw [Band.width_scale, div_mul_eq_mul_div]
    simp_rw [hterm, ← Finset.sum_div]
    exact congrArg (· / c_l) (hcontact_eq j l)
  exact prior_leaf_markers_afford_gen v hκ L b fsp.part.piece
    (fun i g => fsp.dLeafNat i g j l) hD₀ D_k pieceAt hD_disj hD_union hpieceAt_cover
    hc_l (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun m => reqOfProfile_indep v pieceAt _ m) (fun _ _ => rfl)
    hε hH hle_H hprec hstab
    (sum_len_leafReq_dilated_eq fsp v D_k pieceAt hfold_len j l) hcontact_c x hx

/-- A modular prefix tap `(Test.tap ⟨Cut.full I₀, x, hx, P_L⟩ H_P).read L` lies below
`((BProbe.tap H_P).pull (down (dvd_mul_right P_L m'))).raw.read (modO (P_L * m') ∘ x)`! -/
theorem prior_prefix_tap_le_bpre {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} {I₀ : Sector}
    (x : X → 𝓞 K) (hx : A.Typed I₀ x)
    (P_L m' : ℕ) [NeZero P_L] [NeZero m'] {H_P : ℝ} (hH : 0 ≤ H_P) :
    let b_pre : BProbe L.series I₀ (fun _ => ModO K (P_L * m')) :=
      (BProbe.tap H_P).pull (down (dvd_mul_right P_L m'))
    (Test.tap ⟨Cut.full I₀, x, hx, P_L⟩ H_P).read L ≤
      b_pre.raw.read (A := fun _ => A) (fun _ => modO (P_L * m') ∘ x) := by
  intro b_pre
  have hg : ∀ᶠ _ : L.ι in L.U, A.Typed I₀ (modO (P_L * m') ∘ x) :=
    Eventually.of_forall fun _ => hx.post (modO (P_L * m'))
  have hgP : ∀ᶠ _ : L.ι in L.U, A.Typed (Cut.full I₀).I (fun y => modO P_L (x y)) :=
    Eventually.of_forall fun _ => hx.post (modO P_L)
  rw [Read.le_iff]
  intro W z hsees
  rw [World.sees_read hg] at hsees
  rw [Test.read_tap, Tap.read, Read.tapMod_ne_zero]
  dsimp only
  rw [World.sees_read hgP]
  refine ⟨hsees.1, ?_⟩
  have h1 := (World.has_pull.mp hsees.2).2
  have h2 : W.Has (Probe.tap (up H_P) : Probe L.series I₀ (fun _ => ModO K P_L))
      (fun i w => modO P_L (x (z i w))) := by
    rw [raw_tap hH] at h1
    refine h1.congr (Eventually.of_forall fun _ => funext fun _ => ?_)
    exact reduce_modO (dvd_mul_right P_L m') _
  dsimp only [Probe.mask, Cut.full]
  rw [Probe.focus_self]
  exact h2

/-- Any reading `R` whose worlds supply all positive-order jets `(req_k m).order a` on `x` at
height `H_P` dominates `J_prime.raw.read (modO (P_L * m') ∘ x)` for any frame `T_f` (including
`buildFrame L b hκ`, where `T_f.literal = Build.lit L b` definitionally)! -/
theorem prior_jet_prime_le {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    {Pr : Prism v.resPrime K} (b : Budget v.resPrime) (T_f : Frame L.series Pr b) {I₀ : Sector}
    {K_p : ℕ} (D_k : Fin K_p → Band)
    {α_k : Fin K_p → Type*} [∀ m, Fintype (α_k m)]
    (req_k : ∀ m : Fin K_p, LocalReq v.resPrime K (α_k m) 1)
    (P_L m' : ℕ) [NeZero P_L] [NeZero m'] (hd : v.resPrime.val ^ b.n ∣ m')
    {H_P : ℝ}
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (x : X → 𝓞 K) (hx : A.Typed I₀ x)
    (R : Read L.series (fun _ => A))
    (hjets : ∀ (W : World L.series) (z : W.Val (fun _ => X)), W.Sees R z →
      ∀ (m : Fin K_p) (a : α_k m), 0 < (req_k m).order a →
        W.Has (T_f.jet I₀ ((req_k m).slot a) ((req_k m).order a)
          (Strip.rect b (D_k m) H_P)).raw (T_f.push W (fun i w => x (z i w)))) :
    let J_p : BProbe L.series I₀ (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun m : Fin K_p =>
        (Finset.univ.filter fun a : α_k m => 0 < (req_k m).order a).sup fun a =>
          (T_f.jet I₀ ((req_k m).slot a) ((req_k m).order a)
            (Strip.rect b (D_k m) H_P)).pull T_f.lit
    let J : BProbe L.series I₀ (fun _ => ModO K (P_L * m')) :=
      J_p.pull (down (hd.trans (dvd_mul_left m' P_L)))
    J.raw.read (A := fun _ => A) (fun _ => modO (P_L * m') ∘ x) ≤ R := by
  intro J_p J
  have hg : ∀ᶠ _ : L.ι in L.U, A.Typed I₀ (fun y => modO (P_L * m') (x y)) :=
    Eventually.of_forall fun _ => hx.post (modO (P_L * m'))
  rw [Read.le_iff]
  intro W z hsees
  change W.Sees (J.raw.read (A := fun _ => A) (fun _ y => modO (P_L * m') (x y))) z
  rw [World.sees_read hg]
  refine ⟨hsees.assigns, ?_⟩
  have hx_typed : W.Typed I₀ (fun i w => x (z i w)) :=
    hsees.assigns.typed (Eventually.of_forall fun _ => hx)
  have htap0 : W.Has (Probe.tap 0 : Probe L.series I₀ (fun _ => ModO K (P_L * m')))
      (fun i w => modO (P_L * m') (x (z i w))) :=
    World.has_tap.mpr ⟨hx_typed.map (fun _ y => modO (P_L * m') y),
      hsees.assigns.zero.map (fun _ y => modO (P_L * m') (x y))⟩
  rw [BProbe.has_pull]
  refine ⟨htap0, ?_⟩
  have hdown_eq : (fun i w => down (K := K) (hd.trans (dvd_mul_left m' P_L)) i
      (modO (P_L * m') (x (z i w)))) = fun i w => modO (v.resPrime.val ^ b.n) (x (z i w)) := by
    funext i w; exact reduce_modO (hd.trans (dvd_mul_left m' P_L)) _
  rw [hdown_eq]
  have htap0_p : W.Has (Probe.tap 0 : Probe L.series I₀ (fun _ => ModO K (v.resPrime.val ^ b.n)))
      (fun i w => modO (v.resPrime.val ^ b.n) (x (z i w))) :=
    World.has_tap.mpr ⟨hx_typed.map (fun _ y => modO (v.resPrime.val ^ b.n) y),
      hsees.assigns.zero.map (fun _ y => modO (v.resPrime.val ^ b.n) (x y))⟩
  have hbot_p : W.Supplies (.full I₀) (⊥ : BProbe L.series I₀ (fun _ => ModO K (v.resPrime.val ^ b.n)))
      (fun i w => modO (v.resPrime.val ^ b.n) (x (z i w))) := by
    rw [World.supplies_full, raw_bot]; exact htap0_p
  apply World.supplies_full.mp
  let p_a (m : Fin K_p) (a : α_k m) : BProbe L.series I₀ (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
    (T_f.jet I₀ ((req_k m).slot a) ((req_k m).order a)
      (Strip.rect b (D_k m) H_P)).pull T_f.lit
  let p_m (m : Fin K_p) : BProbe L.series I₀ (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
    (Finset.univ.filter fun a : α_k m => 0 < (req_k m).order a).sup (p_a m)
  change W.Supplies (.full I₀) (Finset.univ.sup p_m) _
  refine (World.supplies_finset_sup (W := W) (c := Cut.full I₀) hbot_p).mpr fun m _ => ?_
  dsimp only [p_m]
  refine (World.supplies_finset_sup (W := W) (c := Cut.full I₀) hbot_p).mpr fun a ha => ?_
  rw [World.supplies_full]
  dsimp only [p_a]
  rw [BProbe.has_pull]
  exact ⟨htap0_p, (hjets W z hsees m a (Finset.mem_filter.mp ha).2).congr
    (Eventually.of_forall fun _ => funext fun _ => rfl)⟩

end PriorWindowAndPrefixBridge

/-! ## Section 4 · `HasOrderJet` Bridge for `filteredJetSupply_of_triangularization` -/

section HasOrderJetBridge

variable {K : Type} [Field K] [NumberField K]

/-- Converts `jet_supply_X_primed` on `x` plus an exact difference-form tap `x - y` at height `t`
into `HasOrderJet L W (Cut.full I₀) ⟨g⁻¹, band⟩ q t y` directly usable in
`NeutralSub.filteredJetSupply_of_triangularization`! -/
theorem hasOrderJet_of_jet_supply_diff {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    (W : World L.series) {I₀ : Sector} (g : Gal(K/ℚ)) (band : Band) (q : ℕ)
    {t : ℝ} (ht_nn : 0 ≤ t)
    {x y : W.Val (fun _ => 𝓞 K)}
    (hdiff : W.HasTapMod (Cut.full I₀) t 0 (x - y))
    (hx_jet : ∀ (Pr : Prism v.resPrime K) (b : Budget v.resPrime) (T : Frame L.series Pr b),
      (hReady : Ready T) → 2 * q ≤ b.n → ∀ (D : Band),
      D.scale (freq v κ 0) (freq_pos hReady.pos) = band →
      W.Has (T.jet I₀ (0, emb v g⁻¹) q (Strip.rect b D t)).raw (T.push W x)) :
    HasOrderJet L W (Cut.full I₀) ⟨g⁻¹, band⟩ q t y := by
  have hx_ord : HasOrderJet L W (Cut.full I₀) ⟨g⁻¹, band⟩ q t x := by
    intro Pr _
    refine ⟨0, fun b T hReady _ h2q st hWants => ?_⟩
    have hκ : 0 < κ := hReady.pos
    let D : Band := band.scale (freq v κ 0)⁻¹ (inv_pos.mpr (freq_pos hκ))
    have hD_scale : D.scale (freq v κ 0) (freq_pos hκ) = band := by
      ext
      · change freq v κ 0 * ((freq v κ 0)⁻¹ * band.lo) = band.lo
        rw [mul_inv_cancel_left₀ (freq_pos hκ).ne']
      · change freq v κ 0 * ((freq v κ 0)⁻¹ * band.hi) = band.hi
        rw [mul_inv_cancel_left₀ (freq_pos hκ).ne']
    have hst_le : st ≤ Strip.rect b D t := by
      refine (Strip.le_rect (b := b) (D := D) ht_nn).mpr ⟨?_, hWants.1⟩
      refine Strip.on_of_pos fun r hr hnot => hWants.2 r hr fun hmem => hnot ?_
      have h1 : freq v κ 0 * r ∈ D.scale (freq v κ 0) (freq_pos hκ) := by
        rwa [hD_scale]
      have h2 := (Band.mem_scale (I := D) (c := freq v κ 0) (hc := freq_pos hκ)).mp h1
      rwa [mul_div_cancel_left₀ r (freq_pos hκ).ne'] at h2
    have hhas := hx_jet Pr b T hReady h2q D hD_scale
    exact World.supplies_full.mpr (hhas.mono (T.jet_mono I₀ (0, emb v g⁻¹) q hst_le))
  have hsub := hx_ord.sub (HasOrderJet.exact hdiff)
  have heq : x - (x - y) = y := sub_sub_cancel x y
  rwa [heq] at hsub

end HasOrderJetBridge

/-! ## Section 5 · `Afford`-to-`TestPrice` & Pure-Window Helpers -/

section AffordToTestPriceBridge

variable {K : Type} [Field K] [NumberField K]

/-- Converts a uniform lab-level `Afford (T.read L) ⊥ C` bound into `(P.W v κ).cost T ≤ C`. -/
theorem cost_le_of_afford_bot [Profiles] (P : WindowPrice.System K)
    {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (T : Test K A) {C : ℝ}
    (h : ∀ L : ScaledModel v κ, Afford (A := fun _ => A) (T.read L) ⊥ C) :
    (P.W v κ).cost T ≤ C := by
  transfer_price (P.W_transfer v hκ)
  intro L
  rw [← Asymptotic.const_le (u := L.U), L.const_testPrice]
  have hc := Read.UB.cost (h L)
  rwa [Read.cost_bot, zero_add] at hc

/-- Converts a uniform lab-level `Afford (T₂.read L) (T₁.read L) C` bound into
`(P.W v κ).cost (T₁ + T₂) ≤ (P.W v κ).cost T₁ + C`. -/
theorem cost_le_of_afford_over [Profiles] (P : WindowPrice.System K)
    {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (T₁ T₂ : Test K A) {C : ℝ}
    (h : ∀ L : ScaledModel v κ, Afford (A := fun _ => A) (T₂.read L) (T₁.read L) C) :
    (P.W v κ).cost (T₁ + T₂) ≤ (P.W v κ).cost T₁ + C := by
  transfer_price (P.W_transfer v hκ)
  intro L
  rw [← Asymptotic.const_le (u := L.U), map_add, L.const_testPrice, L.const_testPrice,
    Test.read_add]
  have hub := (h L).sup_left (T₁.read L)
  rw [sup_idem] at hub
  exact Read.UB.cost hub

/-- Every `Win.marker` satisfies the `modeRPFBound_calibrated` full-sector integral hypothesis. -/
lemma win_marker_all_spec {X : Type} {A : Env X} (sec : Sector)
    (x : X → 𝓞 K) (hx : A.Typed sec x) (D : Band) (h : ℝ) :
    (Test.win (Win.marker sec x hx) D h).All (fun w => w.d = 1 ∧ w.cut.J = w.cut.I ∧ w.tau = 0) := by
  rw [Test.all_win]
  exact ⟨rfl, rfl, rfl⟩

omit [NumberField K] in
/-- Every `Test.tap` satisfies the `modeRPFBound_calibrated` hypothesis vacuously. -/
lemma tap_all_spec {X : Type} {A : Env X} (t : Tap K A) (h : ℝ) :
    (Test.tap t h).All (fun w => w.d = 1 ∧ w.cut.J = w.cut.I ∧ w.tau = 0) :=
  Test.all_tap _ t h

end AffordToTestPriceBridge

end TwoBand.Volume
