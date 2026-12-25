import TwoBand.Volume.FrameBridges
import TwoBand.Volume.FrameColdCost
import TwoBand.Volume.FeeBridge
import TwoBand.Volume.PortalBridge
import TwoBand.Volume.D5Helpers
import TwoBand.Archimedean.Main
import TwoBand.Calibration.TreeShadow
import TwoBand.Jets.PortalOverlap

/-!
# M3.9 · Calibrated-Graph Master Assembly Helpers for `PresentedFrame` (§§8.4–8.6)

Standalone preparation module (zero dependency on `TwoBand.Calibration.TheoremC`) assembling
the four global bridges connecting `FrameBridges`, `FrameColdCost`, `FeeBridge`, `PortalBridge`,
`D5Helpers`, `Archimedean.Main`, `TreeShadow`, and `PortalOverlap` for `CalibratedGraphs.lean`:

1. **Section 1 · Dyadic `GateTree` & `MarkingSlot` Family (`dyadicGateTree`, `frameMarkingSlots`)**:
   - Realizes `pf.pres.D : DyadicShareParams` as an exact `GateTree` with depth/share-preserving
     bijection `dyadicGateTreeEquiv : Fin D.numLeaves ≃ LeafPath (dyadicGateTree D)`.
   - Packages `(fsp.part, fsp.dLeafNat)` into `MarkingSlot`s with exact order match (`qPktNat`
     on packet rows, `0` on auxiliary rows), same-label disjointness, and full `IndepOnOrder`.
2. **Section 2 · Scaled Leaf Band Pieces & Master Fee Bound (`leafScaledPieces`, `presentedFrame_fee_master_le`)**:
   - Dilates `leafBandPieces fsp j l` by `c_l⁻¹`, verifies strict separation & nondegeneracy,
     computes `R` and `A_avg` exactly, provides a uniform enlargement threshold `ε₀ > 0`, and
     combines `group_fee_calibrated_le` + `archimedean_leaf_cancellation` + `sum_Dfee_identity`
     into the single quantitative `eq:Dfee` upper bound.
3. **Section 3 · `ColdFlatEquiv` Unification (`coldToFlatEquiv`, `coldFlagMat`, `coldFlagWeight`)**:
   - Unifies the `FrameColdCost` block-ordered coordinates (`coldColEquiv`) and the `FrameBridges`
     flat coordinates (`frameFlatEquiv`), matching flag matrices, flag weights, block assignments,
     and extending `sum_predictor_diff_frame17_flag` to arbitrary `V ⊇ pf.V_set`.
4. **Section 4 · Global Triportal Setup (`exists_framePortal_S0`, `exists_framePortal_depths`, `sum_triportal_main_ge`)**:
   - Constructs `S_0 : Finset Nat.Primes` covering `pf.S_P`, all primes `p ≤ u_max / u_min`,
     and all places where any `g (a p_idx)` or `g (D_piece (eG g) c₀)` has `abv ≠ 1`.
   - Constructs fixed block depths `t_h` and top `U` satisfying positivity, `δ ≤ t_h`,
     `Antitone` in `coldColEquiv` order for base/shifted/flag profiles, and ALL `hgap_U` /
     `hgap_blocks` inequalities of `PortalOverlap.thm_B4_triportal`.
   - Sums the RHS of `PortalOverlap.thm_B4_triportal` weighted by `v.place.weight` over `V_all`
     to prove the global `eq:D5exchange` main-term lower bound (`pivot + vol - det - contact`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real Filter Topology NumberField Matrix
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets
open TwoBand.Archimedean TwoBand.Calibration TwoBand.Jets
open TwoBand.Height TwoBand.Height.MetricFlag TwoBand.Core
open scoped BigOperators Classical OAI.NumberTheory.Beal.Jets

local instance {p : Nat.Primes} : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 :=
      OAI.NumberTheory.Transcendence.Arith.Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

/-! ## Section 1 · Dyadic `GateTree` & `MarkingSlot` Bridge -/

section DyadicGateTreeBridge

/-- Kraft sum identity for `DyadicShareParams.leafExp` matching `exists_gateTree_of_dyadic_shares`. -/
lemma dyadicShareParams_sum_half_pow {N Z_min : ℕ} (D : DyadicShareParams N Z_min) :
    ∑ l : Fin D.numLeaves, (1 / 2 : ℝ) ^ D.leafExp l = 1 := by
  have h := D.sum_leafShare
  simpa [DyadicShareParams.leafShare, one_div] using h

/-- Concrete `GateTree` realizing the dyadic leaf shares of `D : DyadicShareParams N Z_min`. -/
def dyadicGateTree {N Z_min : ℕ} (D : DyadicShareParams N Z_min) : GateTree :=
  (exists_gateTree_of_dyadic_shares (Fintype.card_fin D.numLeaves) D.leafExp
    (dyadicShareParams_sum_half_pow D)).choose

/-- Depth- and share-preserving bijection `Fin D.numLeaves ≃ LeafPath (dyadicGateTree D)`. -/
def dyadicGateTreeEquiv {N Z_min : ℕ} (D : DyadicShareParams N Z_min) :
    Fin D.numLeaves ≃ LeafPath (dyadicGateTree D) :=
  (exists_gateTree_of_dyadic_shares (Fintype.card_fin D.numLeaves) D.leafExp
    (dyadicShareParams_sum_half_pow D)).choose_spec.choose

lemma dyadicGateTreeEquiv_depth {N Z_min : ℕ} (D : DyadicShareParams N Z_min)
    (l : Fin D.numLeaves) :
    (dyadicGateTreeEquiv D l).depth = D.leafExp l :=
  (exists_gateTree_of_dyadic_shares (Fintype.card_fin D.numLeaves) D.leafExp
    (dyadicShareParams_sum_half_pow D)).choose_spec.choose_spec l

lemma dyadicGateTreeEquiv_share {N Z_min : ℕ} (D : DyadicShareParams N Z_min)
    (l : Fin D.numLeaves) :
    (dyadicGateTreeEquiv D l).share = D.leafShare l := by
  unfold LeafPath.share DyadicShareParams.leafShare
  rw [dyadicGateTreeEquiv_depth D l, one_div]

/-- Marking slots on `EM spec.base pf.M` for the augmented packet system with `k_p = |ιP|` marked rows
followed by `k_ext` zero-order rows (`A` and `1`). -/
def frameMarkingSlots {spec : TwoBandSpec} {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (k_ext : ℕ) :
    Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) →
      MarkingSlot (EM spec.base pf.M) (dyadicGateTree pf.pres.D) (Fintype.card pf.pres.ιP + k_ext) :=
  fun u =>
    { g := u.2
      band := fsp.part.piece u.1
      marked := Fin.addCases (motive := fun _ => LeafPath (dyadicGateTree pf.pres.D) → Bool)
        (fun j p => decide (fsp.dLeafNat u.1 u.2 ((Fintype.equivFin pf.pres.ιP).symm j)
          ((dyadicGateTreeEquiv pf.pres.D).symm p) = 1))
        (fun _ _ => false) }

/-- Distinct slots in `frameMarkingSlots` sharing the same Galois automorphism have disjoint bands. -/
lemma frameMarkingSlots_disj {spec : TwoBandSpec} {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (k_ext : ℕ) (u₁ u₂ : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ)) (hne : u₁ ≠ u₂)
    (hg : (frameMarkingSlots fsp k_ext u₁).g = (frameMarkingSlots fsp k_ext u₂).g) :
    Disjoint ((frameMarkingSlots fsp k_ext u₁).band : Set ℝ)
      ((frameMarkingSlots fsp k_ext u₂).band : Set ℝ) := by
  have hi : u₁.1 ≠ u₂.1 := fun h => hne (Prod.ext h hg)
  exact fsp.part.disjoint_coe hi

/-- On packet row `j < |ιP|`, the `MarkingSlot.order` equals `fsp.qPktNat`. -/
lemma frameMarkingSlots_order_pkt {spec : TwoBandSpec} {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (k_ext : ℕ) (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ))
    (j : Fin (Fintype.card pf.pres.ιP)) :
    (frameMarkingSlots fsp k_ext (i, g)).order (Fin.castAdd k_ext j) =
      fsp.qPktNat i g ((Fintype.equivFin pf.pres.ιP).symm j) := by
  unfold MarkingSlot.order frameMarkingSlots
  dsimp only
  simp_rw [Fin.addCases_left (motive := fun _ => LeafPath (dyadicGateTree pf.pres.D) → Bool)]
  rw [← Equiv.sum_comp (dyadicGateTreeEquiv pf.pres.D)]
  have hsum_nat : (∑ l : Fin pf.pres.D.numLeaves,
      if decide (fsp.dLeafNat i g ((Fintype.equivFin pf.pres.ιP).symm j)
        ((dyadicGateTreeEquiv pf.pres.D).symm (dyadicGateTreeEquiv pf.pres.D l)) = 1) = true
      then 1 else 0) =
      ∑ l : Fin pf.pres.D.numLeaves,
        fsp.dLeafNat i g ((Fintype.equivFin pf.pres.ιP).symm j) l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Equiv.symm_apply_apply]
    have hle := fsp.hdLeaf_le i g ((Fintype.equivFin pf.pres.ιP).symm j) l
    by_cases h1 : fsp.dLeafNat i g ((Fintype.equivFin pf.pres.ιP).symm j) l = 1
    · simp [h1]
    · have h0 : fsp.dLeafNat i g ((Fintype.equivFin pf.pres.ιP).symm j) l = 0 := by omega
      simp [h0]
  rw [hsum_nat]
  -- Compare via real cast using `pf.pres.hpkt_sum` at `pieceMid fsp i`!
  have hreal : ((∑ l : Fin pf.pres.D.numLeaves,
      fsp.dLeafNat i g ((Fintype.equivFin pf.pres.ιP).symm j) l : ℕ) : ℝ) =
      (fsp.qPktNat i g ((Fintype.equivFin pf.pres.ιP).symm j) : ℝ) := by
    rw [Nat.cast_sum]
    have hu := pieceMid_mem fsp i
    have hsum := pf.pres.hpkt_sum ((Fintype.equivFin pf.pres.ιP).symm j)
      (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) (pieceMid fsp i)
    rw [fsp.hqPkt_on i g _ (pieceMid fsp i) hu] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun l _ => (fsp.hdLeaf_on i g _ l (pieceMid fsp i) hu).symm
  exact_mod_cast hreal

/-- On every auxiliary zero-order row `j ≥ |ιP|`, the `MarkingSlot.order` is `0`. -/
lemma frameMarkingSlots_order_ext {spec : TwoBandSpec} {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (k_ext : ℕ) (u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ)) (j : Fin k_ext) :
    (frameMarkingSlots fsp k_ext u).order (Fin.natAdd (Fintype.card pf.pres.ιP) j) = 0 := by
  unfold MarkingSlot.order frameMarkingSlots
  dsimp only
  simp [Fin.addCases_right (motive := fun _ => LeafPath (dyadicGateTree pf.pres.D) → Bool)]

/-- **Row Independence (`IndepOnOrder`) for the Augmented Packet System:**
if `L_tot` has top `|ιP|` rows equal to `(a j) * pf.frame.rows j` reindexed by `eC : Fin r ≃ Fin (2m+1) ⊕ ιH`
with `∀ j, a j ≠ 0`, then `IndepOnOrder L_tot ((frameMarkingSlots fsp k_ext u).order)` holds on every slot `u`! -/
theorem frameMarkingSlots_indepOnOrder {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (k_ext : ℕ) {r : ℕ}
    (eC : Fin r ≃ Fin (2 * pf.m + 1) ⊕ pf.pres.ιH)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (L_tot : Fin (Fintype.card pf.pres.ιP + k_ext) → Fin r → 𝓞 (EM spec.base pf.M))
    (hL_top : ∀ (j : Fin (Fintype.card pf.pres.ιP)) (col : Fin r),
      (L_tot (Fin.castAdd k_ext j) col : EM spec.base pf.M) =
        (a ((Fintype.equivFin pf.pres.ιP).symm j) : EM spec.base pf.M) *
          pf.frame.rows ((Fintype.equivFin pf.pres.ιP).symm j) (eC col))
    (u : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ)) :
    IndepOnOrder L_tot (frameMarkingSlots fsp k_ext u).order := by
  unfold IndepOnOrder
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Every active index `idx : {i // 0 < order i}` must be in the top `|ιP|` rows!
  have hlt_pkt : ∀ idx : {i : Fin (Fintype.card pf.pres.ιP + k_ext) //
      0 < (frameMarkingSlots fsp k_ext u).order i},
      idx.1.val < Fintype.card pf.pres.ιP := by
    intro idx
    by_contra hge
    have hge' : Fintype.card pf.pres.ιP ≤ idx.1.val := not_lt.mp hge
    let j_ext : Fin k_ext := ⟨idx.1.val - Fintype.card pf.pres.ιP, by have := idx.1.isLt; omega⟩
    have heq : idx.1 = Fin.natAdd (Fintype.card pf.pres.ιP) j_ext :=
      Fin.ext (by dsimp only [j_ext, Fin.natAdd]; omega)
    have h0 := frameMarkingSlots_order_ext fsp k_ext u j_ext
    rw [← heq] at h0
    have hpos := idx.2
    omega
  -- Extend `c` to `c_all : pf.pres.ιP → EM spec.base pf.M` multiplied by `a p_idx` and apply `pf.mfr.M_inv`!
  let eP := Fintype.equivFin pf.pres.ιP
  let v_in : pf.pres.ιP → EM spec.base pf.M := fun p =>
    if h : 0 < (frameMarkingSlots fsp k_ext u).order (Fin.castAdd k_ext (eP p)) then
      c ⟨Fin.castAdd k_ext (eP p), h⟩ * (a p : EM spec.base pf.M)
    else 0
  have hv_mul : ∀ col : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH,
      ∑ p : pf.pres.ιP, v_in p * pf.mfr.M p col = 0 := by
    intro col
    have hcol := congrFun hc (eC.symm col)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, rowToField] at hcol
    rw [← hcol]
    symm
    refine Finset.sum_bij_ne_zero
      (fun idx _ _ => eP.symm ⟨idx.1.val, hlt_pkt idx⟩)
      (fun _ _ _ => Finset.mem_univ _)
      (fun idx₁ _ _ idx₂ _ _ heq => by
        have hval : (⟨idx₁.1.val, hlt_pkt idx₁⟩ : Fin (Fintype.card pf.pres.ιP)) =
            ⟨idx₂.1.val, hlt_pkt idx₂⟩ := eP.symm.injective heq
        exact Subtype.ext (Fin.ext (congrArg (Fin.val : Fin (Fintype.card pf.pres.ιP) → ℕ) hval)))
      (fun p _ hp => by
        have hpos : 0 < (frameMarkingSlots fsp k_ext u).order (Fin.castAdd k_ext (eP p)) := by
          by_contra hnp
          exact hp (by dsimp only [v_in]; rw [dite_eq_right hnp, zero_mul])
        refine ⟨⟨Fin.castAdd k_ext (eP p), hpos⟩, Finset.mem_univ _, ?_, ?_⟩
        · intro h0; apply hp
          have hco : (L_tot (Fin.castAdd k_ext (eP p)) (eC.symm col) : EM spec.base pf.M) =
              (a p : EM spec.base pf.M) * pf.mfr.M p col := by
            rw [hL_top (eP p) (eC.symm col), Equiv.symm_apply_apply, Equiv.apply_symm_apply, pf.hframe_rows]
          dsimp only [v_in]
          rw [dite_eq_left hpos, mul_assoc, ← hco]
          exact h0
        · simp)
      (fun idx _ _ => by
        let j : Fin (Fintype.card pf.pres.ιP) := ⟨idx.1.val, hlt_pkt idx⟩
        have hidx_eq : idx.1 = Fin.castAdd k_ext j := Fin.ext rfl
        have hpos : 0 < (frameMarkingSlots fsp k_ext u).order (Fin.castAdd k_ext (eP (eP.symm j))) := by
          rw [Equiv.apply_symm_apply, ← hidx_eq]; exact idx.2
        dsimp only [v_in]
        rw [dite_eq_left hpos]
        have hsub : (⟨Fin.castAdd k_ext (eP (eP.symm j)), hpos⟩ :
            {i : Fin (Fintype.card pf.pres.ιP + k_ext) // 0 < (frameMarkingSlots fsp k_ext u).order i}) = idx := by
          apply Subtype.ext; apply Fin.ext
          change (eP (eP.symm j)).val = idx.1.val
          rw [Equiv.apply_symm_apply]
        rw [hsub, mul_assoc]
        congr 1
        have hL_j : (L_tot idx.1 (eC.symm col) : EM spec.base pf.M) =
            (a (eP.symm j) : EM spec.base pf.M) * pf.mfr.M (eP.symm j) col := by
          rw [hidx_eq, hL_top j (eC.symm col), Equiv.apply_symm_apply, pf.hframe_rows]
        exact hL_j)
  have hv_zero : ∀ p : pf.pres.ιP, v_in p = 0 := fun p => by
    have h1 : v_in p = ∑ q : pf.pres.ιP, v_in q * (pf.mfr.M * pf.mfr.M_inv) q p := by
      rw [pf.mfr.h_mul]
      simp [Matrix.one_apply]
    rw [h1]
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun col _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, hv_mul col, zero_mul]
  intro idx
  let j : Fin (Fintype.card pf.pres.ιP) := ⟨idx.1.val, hlt_pkt idx⟩
  have hidx_eq : idx.1 = Fin.castAdd k_ext j := Fin.ext rfl
  have hv0 := hv_zero (eP.symm j)
  have hpos : 0 < (frameMarkingSlots fsp k_ext u).order (Fin.castAdd k_ext (eP (eP.symm j))) := by
    rw [Equiv.apply_symm_apply, ← hidx_eq]; exact idx.2
  dsimp only [v_in] at hv0
  rw [dite_eq_left hpos] at hv0
  have hsub : (⟨Fin.castAdd k_ext (eP (eP.symm j)), hpos⟩ :
      {i : Fin (Fintype.card pf.pres.ιP + k_ext) // 0 < (frameMarkingSlots fsp k_ext u).order i}) = idx := by
    apply Subtype.ext; apply Fin.ext
    change (eP (eP.symm j)).val = idx.1.val
    rw [Equiv.apply_symm_apply]
  rw [hsub] at hv0
  exact (mul_eq_zero.mp hv0).resolve_right (RingOfIntegers.coe_ne_zero_iff.mpr (ha_ne (eP.symm j)))

end DyadicGateTreeBridge

/-! ## Section 2 · Scaled Leaf Band Pieces & Master Fee Bound (`eq:Dfee`) -/

section LeafFeeMaster

private lemma mergeTouching_strict {G : Type*} (g : G) :
    ∀ L : List (BandPiece G),
      (∀ b ∈ L, b.q < b.p) → ∀ b ∈ mergeTouching g L, b.q < b.p
  | [], _, _, hb => by simp [mergeTouching] at hb
  | [x], hlt, b, hb => by
    simp only [mergeTouching, List.mem_singleton] at hb
    subst hb; exact hlt b (List.mem_singleton_self _)
  | b₁ :: b₂ :: rest, hlt, b, hb => by
    unfold mergeTouching at hb
    split_ifs at hb with h
    · refine mergeTouching_strict g _ ?_ b hb
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hrest
      · have h1 := hlt b₁ (List.mem_cons_self ..)
        have h2 := hlt b₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        dsimp only
        linarith
      · exact hlt y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
    · rcases List.mem_cons.mp hb with rfl | htail
      · exact hlt b (List.mem_cons_self ..)
      · refine mergeTouching_strict g (b₂ :: rest) ?_ b htail
        intro y hy; exact hlt y (List.mem_cons_of_mem _ hy)
termination_by L => L.length

/-- Every reciprocal band piece in `leafBandPieces fsp j l` is strictly nondegenerate (`b.q < b.p`). -/
theorem leafBandPieces_strict {spec : TwoBandSpec} {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    ∀ b ∈ leafBandPieces fsp j l, b.q < b.p := by
  intro b hb
  rcases List.mem_flatMap.mp hb with ⟨g, _, hbg⟩
  refine mergeTouching_strict g (leafBandPiecesForRaw fsp j l g) ?_ b hbg
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  exact one_div_lt_one_div_of_lt (fsp.part.piece i).pos (fsp.part.piece i).lt

/-- Reciprocal band pieces for leaf `(j, l)` dilated by `c_l⁻¹` (matching frequency dilation `c_l`). -/
def leafScaledPieces {spec : TwoBandSpec} {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    List (BandPiece Gal(EM spec.base pf.M / ℚ)) :=
  (leafBandPieces fsp j l).map (BandPiece.scale (inv_pos.mpr (pf.pres.D.leafShare_pos l)))

lemma leafScaledPieces_strictlySeparated {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    StrictlySeparated (leafScaledPieces fsp j l) :=
  StrictlySeparated.scale (inv_pos.mpr (pf.pres.D.leafShare_pos l))
    (leafBandPieces_strictGap fsp j l)

lemma leafScaledPieces_strict {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    ∀ b ∈ leafScaledPieces fsp j l, b.q < b.p := by
  intro b hb
  rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
  exact mul_lt_mul_of_pos_left (leafBandPieces_strict fsp j l x hx)
    (inv_pos.mpr (pf.pres.D.leafShare_pos l))

lemma leafScaledPieces_R_eq {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    Archimedean.R (leafScaledPieces fsp j l) =
      R_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l := by
  unfold leafScaledPieces
  rw [Archimedean.R_scale (inv_pos.mpr (pf.pres.D.leafShare_pos l)), R_leafBandPieces fsp j l,
    inv_mul_eq_div]

lemma leafScaledPieces_A_avg_eq {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (leafScaledPieces fsp j l) =
      (1 / pf.pres.D.leafShare l) *
        (A_Gamma pf.F_data (pf.pres.d_leaf j l) +
          (1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi)) * R_slot pf.F_data (pf.pres.d_leaf j l)) := by
  unfold leafScaledPieces
  rw [A_avg_scale (Archimedean.conjAction (K := EM spec.base pf.M))
      (inv_pos.mpr (pf.pres.D.leafShare_pos l)) (leafBandPieces_disjointInteriors fsp j l),
    A_avg_leafBandPieces fsp j l, ← one_div]

/-- Uniform enlargement threshold `ε₀ > 0` across ALL `(j, l)` keeping every enlarged leaf list
interior-disjoint and strictly nondegenerate (`q < p`). -/
theorem leafScaledPieces_enlarge_disjoint {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ) (hε : 0 ≤ ε), ε < ε₀ →
      ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves),
        Archimedean.DisjointInteriors (enlargeList hε (leafScaledPieces fsp j l)) ∧
        ∀ b ∈ enlargeList hε (leafScaledPieces fsp j l), b.q < b.p := by
  have hsingle : ∀ p : pf.pres.ιP × Fin pf.pres.D.numLeaves,
      ∃ δ : ℝ, 0 < δ ∧ ∀ (ε : ℝ) (hε : 0 ≤ ε), ε < δ →
        Archimedean.DisjointInteriors (enlargeList hε (leafScaledPieces fsp p.1 p.2)) :=
    fun p => enlargeList_disjoint_of_strictlySeparated (leafScaledPieces fsp p.1 p.2)
      (leafScaledPieces_strictlySeparated fsp p.1 p.2)
  choose δ hδ_pos hδ_spec using hsingle
  let S : Finset (pf.pres.ιP × Fin pf.pres.D.numLeaves) := Finset.univ
  by_cases hne : S.Nonempty
  · let ε₀ : ℝ := S.inf' hne δ
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hne).mpr fun p _ => hδ_pos p
    refine ⟨ε₀, hε₀_pos, fun ε hε hlt j l => ⟨?_, fun b hb => ?_⟩⟩
    · exact hδ_spec (j, l) ε hε (lt_of_lt_of_le hlt (Finset.inf'_le δ (Finset.mem_univ (j, l))))
    · rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
      exact enlargePiece_strict hε (leafScaledPieces_strict fsp j l x hx)
  · refine ⟨1, zero_lt_one, fun ε hε _ j l => ?_⟩
    exact absurd ⟨(j, l), Finset.mem_univ _⟩ hne

/-- **Master Quantitative `eq:Dfee` Leaf-Fee Bound (`presentedFrame_fee_master_le`):**
combines `group_fee_calibrated_le`, `archimedean_leaf_cancellation`, `sum_Dfee_identity`,
`leafScaledPieces_R_eq`, and `leafScaledPieces_A_avg_eq` to bound the sum over all `(j, l)` of the
enlarged `modeRPFBound_calibrated` group terms by the exact `VolumeIneq.Calibrated.fee_le` main term
`W_bar * mass + energy + leaf + old` plus an explicit vanishing error sum! -/
theorem presentedFrame_fee_master_le {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    {ε : ℝ} (hε : 0 ≤ ε)
    (ω_ratio : pf.pres.ιP → Fin pf.pres.D.numLeaves → ℝ)
    (hω_nn : ∀ j l, 0 ≤ ω_ratio j l)
    (Y_val : pf.pres.ιP → Fin pf.pres.D.numLeaves → ℝ)
    (hY_ge : ∀ j l, 1 ≤ Y_val j l)
    (W_bar : ℝ) (ℓ_bar : Fin pf.pres.D.numLeaves → ℝ)
    (logY_err : pf.pres.ιP → Fin pf.pres.D.numLeaves → ℝ)
    (hlogY_le : ∀ j l,
      Real.log (Y_val j l) ≤
        pf.pres.D.leafShare l * W_bar +
          (ℓ_bar l + B_slot pf.F_data (pf.pres.d_leaf j l)) / (Fintype.card pf.F_data.G : ℝ) +
          D_E pf.F_data / 2 - (1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi)) + logY_err j l) :
    let e : ℝ := (Fintype.card pf.F_data.G : ℝ)
    let log2pie : ℝ := (1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi))
    let J0 (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) := leafScaledPieces fsp j l
    let Jeps (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) := enlargeList hε (J0 j l)
    let logY_nom (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) : ℝ :=
      pf.pres.D.leafShare l * W_bar +
        (ℓ_bar l + B_slot pf.F_data (pf.pres.d_leaf j l)) / e + D_E pf.F_data / 2 - log2pie
    let tail_c (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) : ℝ :=
      1 / 2 + Archimedean.C_star * (((Jeps j l).length - 1 : ℕ) : ℝ)
    let errTerm (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) : ℝ :=
      let R0 := Archimedean.R (J0 j l)
      let Rj := Archimedean.R (Jeps j l)
      let A0 := Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (J0 j l)
      let Aeps := Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (Jeps j l)
      let lnom := logY_nom j l + logY_err j l
      (|ω_ratio j l - 1| *
          (|R0 * lnom + A0| + |Rj - R0| * |lnom| + |Aeps - A0| + Rj * tail_c j l / Y_val j l) +
        |Rj - R0| * |lnom| + |Aeps - A0| + Rj * tail_c j l / Y_val j l) +
        R0 * logY_err j l
    ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
        ω_ratio j l *
          (Archimedean.R (Jeps j l) * Real.log (Y_val j l) +
            Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (Jeps j l) +
            Archimedean.R (Jeps j l) * tail_c j l / Y_val j l) ≤
      W_bar * (∑ j : pf.pres.ιP, pf.X.R_pkt j) +
        (∑ j : pf.pres.ιP, pf.X.leafEnergySum j) +
        (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
          C_slot pf.F_data (pf.pres.d_leaf j l) / pf.pres.D.leafShare l) +
        (∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves,
          R_slot pf.F_data (pf.pres.d_leaf j l) * ℓ_bar l / (pf.pres.D.leafShare l * e)) +
        ∑ j : pf.pres.ιP, ∑ l : Fin pf.pres.D.numLeaves, errTerm j l := by
  intro e log2pie J0 Jeps logY_nom tail_c errTerm
  rw [← sum_Dfee_identity pf W_bar ℓ_bar, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  have hR_nn : 0 ≤ Archimedean.R (Jeps j l) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr ((Jeps j l).get i).hle
  have htail_nn : 0 ≤ tail_c j l := by
    dsimp only [tail_c]
    have hCs : 0 ≤ Archimedean.C_star := by unfold Archimedean.C_star; positivity
    positivity
  have hgrp := group_fee_calibrated_le
    (R_0 := Archimedean.R (J0 j l))
    (A_eps := Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (Jeps j l))
    (A_0 := Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (J0 j l))
    (hω_nn j l) hR_nn (hY_ge j l) htail_nn (hlogY_le j l)
  have hbool : ∀ g u, pf.pres.d_leaf j l g u = 0 ∨ pf.pres.d_leaf j l g u = 1 := fun g u => by
    obtain ⟨m, hle, hm⟩ := d_leaf_isNat pf j l g u
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · left; rw [hm]; norm_num
    · right; rw [hm]; norm_num
  have hcancel := archimedean_leaf_cancellation pf.F_data (pf.pres.hleaf_spec j l).1 hbool
    (pf.pres.D.leafShare_pos l).ne' W_bar (ℓ_bar l)
  have hmain_eq :
      Archimedean.R (J0 j l) * (logY_nom j l + logY_err j l) +
        Archimedean.A_avg (Archimedean.conjAction (K := EM spec.base pf.M)) (J0 j l) =
      (W_bar * R_slot pf.F_data (pf.pres.d_leaf j l) +
        (1 / pf.pres.D.leafShare l) *
          (W_energy pf.F_data (pf.pres.d_leaf j l) +
            C_slot pf.F_data (pf.pres.d_leaf j l) +
            R_slot pf.F_data (pf.pres.d_leaf j l) * ℓ_bar l / e)) +
        Archimedean.R (J0 j l) * logY_err j l := by
    rw [mul_add, add_right_comm]
    congr 1
    dsimp only [J0, logY_nom, e, log2pie]
    rw [leafScaledPieces_R_eq fsp j l, leafScaledPieces_A_avg_eq fsp j l]
    exact hcancel
  dsimp only [errTerm, logY_nom, e, log2pie] at hmain_eq ⊢
  linarith [hgrp, hmain_eq]

end LeafFeeMaster

/-! ## Section 3 · `ColdFlatEquiv` Unification (`FrameColdCost` ↔ `FrameBridges`) -/

section ColdFlatUnification

/-- Canonical bijection between `FrameColdCost`'s block-ordered coordinates `Fin (frameRank pf)`
and `FrameBridges`'s flat coordinates `Fin (frameTotalRank pf)`. -/
def coldToFlatEquiv {spec : TwoBandSpec} (pf : PresentedFrame spec) :
    Fin (frameRank pf) ≃ Fin (frameTotalRank pf) :=
  (coldColEquiv pf).trans (frameFlatEquiv pf).symm

lemma frameFlatEquiv_coldToFlatEquiv {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (j : Fin (frameRank pf)) :
    frameFlatEquiv pf (coldToFlatEquiv pf j) = coldColEquiv pf j :=
  Equiv.apply_symm_apply _ _

lemma frameYBlock_coldToFlatEquiv {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (j : Fin (frameRank pf)) :
    frameYBlock pf (coldToFlatEquiv pf j) = frameBlockOfCol pf j := by
  simp only [frameYBlock, frameBlockOfCol, frameFlatEquiv_coldToFlatEquiv]

lemma coldToFlatEquiv_sym {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (r_idx : Fin (2 * pf.m + 1)) :
    coldToFlatEquiv pf ⟨frameBlockStart pf (frameSymBlockIdx pf) + r_idx.val, by
      have hle := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
      have hr := frameBlockRank_sym pf; have := r_idx.isLt; omega⟩ =
      Fin.castAdd (Fintype.card pf.pres.ιH) r_idx := by
  apply (frameFlatEquiv pf).injective
  rw [frameFlatEquiv_coldToFlatEquiv, coldColEquiv_sym pf r_idx, frameFlatEquiv_castAdd]

lemma coldToFlatEquiv_scalar {spec : TwoBandSpec} (pf : PresentedFrame spec) (h : pf.pres.ιH) :
    coldToFlatEquiv pf ⟨frameBlockStart pf (pf.mfr.blockEquiv.symm (some h)), by
      have hle := frameBlockStart_add_rank_le pf (pf.mfr.blockEquiv.symm (some h))
      have hr := frameBlockRank_scalar pf h; omega⟩ =
      Fin.natAdd (2 * pf.m + 1) (Fintype.equivFin pf.pres.ιH h) := by
  apply (frameFlatEquiv pf).injective
  rw [frameFlatEquiv_coldToFlatEquiv, coldColEquiv_scalar pf h, frameFlatEquiv_natAdd,
    Equiv.symm_apply_apply]

/-- Block-ordered unimodular flag matrix over ALL finite places `v : FinPlace (EM spec.base pf.M)`:
equals `frameFlagMat pf v` on `pf.V_set` and `1` outside. -/
def coldFlagMat {spec : TwoBandSpec} (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    Matrix (Fin (frameRank pf)) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)) :=
  if v ∈ pf.V_set then frameFlagMat pf v else 1

/-- Block-ordered flag weights over ALL finite places `v : FinPlace (EM spec.base pf.M)`:
equals `frameFlagWeight pf ⟨v, hv⟩` on `pf.V_set` and `0` outside. -/
def coldFlagWeight {spec : TwoBandSpec} (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    Fin (frameRank pf) → ℝ :=
  if hv : v ∈ pf.V_set then frameFlagWeight pf ⟨v, hv⟩ else 0

lemma coldFlagMat_det {spec : TwoBandSpec} (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    (coldFlagMat pf v).det = 1 := by
  unfold coldFlagMat
  split_ifs
  · exact frameFlagMat_det pf v
  · exact Matrix.det_one

lemma coldFlagWeight_sum_zero {spec : TwoBandSpec} (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    ∑ j : Fin (frameRank pf), coldFlagWeight pf v j = 0 := by
  unfold coldFlagWeight
  split_ifs with hv
  · exact frameFlagWeight_sum_zero pf ⟨v, hv⟩
  · simp

private lemma frameFlagMat2Int_eq_flagMatInt {spec : TwoBandSpec} (pf : PresentedFrame spec)
    {v : FinPlace (EM spec.base pf.M)} (hv : v ∈ pf.V_set) :
    frameFlagMat2Int pf v = fun i j => (flagMatZ pf v i j : 𝓞 (EM spec.base pf.M)) := by
  ext i j
  unfold frameFlagMat2Int flagMatZ
  rw [ite_eq_left hv]
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact matrix compatibility: `coldFlagMat pf v` is `frameFlagMatFlat pf v` reindexed by `coldToFlatEquiv`. -/
theorem coldFlagMat_eq_submatrix_flat {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (v : FinPlace (EM spec.base pf.M)) :
    coldFlagMat pf v =
      (frameFlagMatFlat pf v).submatrix (coldToFlatEquiv pf) (coldToFlatEquiv pf) := by
  ext i j
  rw [Matrix.submatrix_apply]
  unfold coldFlagMat frameFlagMatFlat symFlagMatrixIntFrame
  by_cases hv : v ∈ pf.V_set
  · rw [ite_eq_left hv, ite_eq_left hv]
    simp only [frameFlagMat, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases hi : coldColEquiv pf i with
    | inl ki =>
      have hi_flat : coldToFlatEquiv pf i = Fin.castAdd (Fintype.card pf.pres.ιH) ki.rev := by
        apply (frameFlatEquiv pf).injective
        rw [frameFlatEquiv_coldToFlatEquiv, hi, frameFlatEquiv_castAdd, Fin.rev_rev]
      rw [hi_flat]
      cases hj : coldColEquiv pf j with
      | inl kj =>
        have hj_flat : coldToFlatEquiv pf j = Fin.castAdd (Fintype.card pf.pres.ιH) kj.rev := by
          apply (frameFlatEquiv pf).injective
          rw [frameFlatEquiv_coldToFlatEquiv, hj, frameFlatEquiv_castAdd, Fin.rev_rev]
        rw [hj_flat]
        simp only [finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁,
          frameFlagMat2Int_eq_flagMatInt pf hv]
      | inr hj₀ =>
        have hj_flat : coldToFlatEquiv pf j = Fin.natAdd (2 * pf.m + 1) (Fintype.equivFin pf.pres.ιH hj₀) := by
          apply (frameFlatEquiv pf).injective
          rw [frameFlatEquiv_coldToFlatEquiv, hj, frameFlatEquiv_natAdd, Equiv.symm_apply_apply]
        rw [hj_flat]
        simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    | inr hi₀ =>
      have hi_flat : coldToFlatEquiv pf i = Fin.natAdd (2 * pf.m + 1) (Fintype.equivFin pf.pres.ιH hi₀) := by
        apply (frameFlatEquiv pf).injective
        rw [frameFlatEquiv_coldToFlatEquiv, hi, frameFlatEquiv_natAdd, Equiv.symm_apply_apply]
      rw [hi_flat]
      cases hj : coldColEquiv pf j with
      | inl kj =>
        have hj_flat : coldToFlatEquiv pf j = Fin.castAdd (Fintype.card pf.pres.ιH) kj.rev := by
          apply (frameFlatEquiv pf).injective
          rw [frameFlatEquiv_coldToFlatEquiv, hj, frameFlatEquiv_castAdd, Fin.rev_rev]
        rw [hj_flat]
        simp only [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      | inr hj₀ =>
        have hj_flat : coldToFlatEquiv pf j = Fin.natAdd (2 * pf.m + 1) (Fintype.equivFin pf.pres.ιH hj₀) := by
          apply (frameFlatEquiv pf).injective
          rw [frameFlatEquiv_coldToFlatEquiv, hj, frameFlatEquiv_natAdd, Equiv.symm_apply_apply]
        rw [hj_flat]
        simp only [finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          Equiv.apply_eq_iff_eq]
  · rw [ite_eq_right hv, ite_eq_right hv, Matrix.fromBlocks_one]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq]

/-- Exact flag-weight compatibility: `coldFlagWeight pf v j = frameFlagWeightsFlat fsp v (coldToFlatEquiv pf j)`. -/
theorem coldFlagWeight_eq_flat {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M)) (j : Fin (frameRank pf)) :
    coldFlagWeight pf v j = frameFlagWeightsFlat fsp v (coldToFlatEquiv pf j) := by
  unfold coldFlagWeight frameFlagWeightsFlat
  by_cases hv : v ∈ pf.V_set
  · rw [dite_eq_left hv]
    unfold frameFlagWeight
    cases hj : coldColEquiv pf j with
    | inl k_idx =>
      have hj_flat : coldToFlatEquiv pf j = Fin.castAdd (Fintype.card pf.pres.ιH) k_idx.rev := by
        apply (frameFlatEquiv pf).injective
        rw [frameFlatEquiv_coldToFlatEquiv, hj, frameFlatEquiv_castAdd, Fin.rev_rev]
      rw [hj_flat, Fin.addCases_left]
      dsimp only [frameSymBlock, AdmissibleBlock.flagWeights, frameSymData]
      rw [ite_eq_left hv, ite_eq_left hv, pf.hX_w_v ⟨v, hv⟩, Fin.val_rev]
      have hle : k_idx.val ≤ 2 * pf.m := by have := k_idx.isLt; omega
      have hsub : 2 * pf.m + 1 - (k_idx.val + 1) = 2 * pf.m - k_idx.val := by omega
      rw [hsub, Nat.cast_sub hle]
      push_cast
      ring
    | inr h₀ =>
      have hj_flat : coldToFlatEquiv pf j = Fin.natAdd (2 * pf.m + 1) (Fintype.equivFin pf.pres.ιH h₀) := by
        apply (frameFlatEquiv pf).injective
        rw [frameFlatEquiv_coldToFlatEquiv, hj, frameFlatEquiv_natAdd, Equiv.symm_apply_apply]
      rw [hj_flat, Fin.addCases_right]
  · rw [dite_eq_right hv]
    dsimp only [Pi.zero_apply]
    refine Fin.addCases (motive := fun c => (0 : ℝ) =
      Fin.addCases (fun k_rev => (frameSymBlock fsp).flagWeights v k_rev) (fun _ => 0) c)
      (fun k_rev => ?_) (fun _ => ?_) (coldToFlatEquiv pf j)
    · rw [Fin.addCases_left]
      dsimp only [frameSymBlock, AdmissibleBlock.flagWeights, frameSymData]
      rw [ite_eq_right hv]; rfl
    · rw [Fin.addCases_right]

/-- Inside the symmetric block `none`, `coldFlagWeight` is antitone; on all other blocks it is `0`. -/
lemma coldFlagWeight_antitone_on_block {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (v : FinPlace (EM spec.base pf.M)) {j₁ j₂ : Fin (frameRank pf)}
    (hblk : frameBlockOfCol pf j₁ = frameBlockOfCol pf j₂) (hle : j₁ ≤ j₂) :
    coldFlagWeight pf v j₂ ≤ coldFlagWeight pf v j₁ := by
  unfold coldFlagWeight
  by_cases hv : v ∈ pf.V_set
  · rw [dite_eq_left hv]
    -- Reexpress `j₁, j₂` via `frameColBlockEquiv`!
    set p₁ := (frameColBlockEquiv pf).symm j₁
    set p₂ := (frameColBlockEquiv pf).symm j₂
    have hj₁ : frameColBlockEquiv pf p₁ = j₁ := Equiv.apply_symm_apply _ _
    have hj₂ : frameColBlockEquiv pf p₂ = j₂ := Equiv.apply_symm_apply _ _
    have hb₁ : p₁.1 = frameBlockOfCol pf j₁ := by
      rw [← hj₁]; exact (frameBlockOfCol_start_add pf p₁.1 p₁.2).symm
    have hb₂ : p₂.1 = frameBlockOfCol pf j₂ := by
      rw [← hj₂]; exact (frameBlockOfCol_start_add pf p₂.1 p₂.2).symm
    have hpeq : p₁.1 = p₂.1 := hb₁.trans (hblk.trans hb₂.symm)
    by_cases hsym : p₁.1 = frameSymBlockIdx pf
    · have hp₂_sym : p₂.1 = frameSymBlockIdx pf := hpeq.symm.trans hsym
      let r₁ : Fin (2 * pf.m + 1) := Fin.cast (by rw [hsym, frameBlockRank_sym pf]) p₁.2
      let r₂ : Fin (2 * pf.m + 1) := Fin.cast (by rw [hp₂_sym, frameBlockRank_sym pf]) p₂.2
      have hj₁_eq : j₁ = ⟨frameBlockStart pf (frameSymBlockIdx pf) + r₁.val, by
          have hle' := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
          have hr := frameBlockRank_sym pf; have := r₁.isLt; omega⟩ := by
        apply Fin.ext
        have hval := congrArg Fin.val hj₁
        rw [← hval]
        simp [frameColBlockEquiv, hsym, r₁]
      have hj₂_eq : j₂ = ⟨frameBlockStart pf (frameSymBlockIdx pf) + r₂.val, by
          have hle' := frameBlockStart_add_rank_le pf (frameSymBlockIdx pf)
          have hr := frameBlockRank_sym pf; have := r₂.isLt; omega⟩ := by
        apply Fin.ext
        have hval := congrArg Fin.val hj₂
        rw [← hval]
        simp [frameColBlockEquiv, hp₂_sym, r₂]
      have hr_le : r₁.val ≤ r₂.val := by
        have hval : j₁.val ≤ j₂.val := hle
        rw [hj₁_eq, hj₂_eq] at hval
        dsimp only at hval
        omega
      rw [hj₁_eq, hj₂_eq, frameFlagWeight_sym pf ⟨v, hv⟩ r₁, frameFlagWeight_sym pf ⟨v, hv⟩ r₂]
      have hw_nn : 0 ≤ pf.X.w_v ⟨v, hv⟩ := by
        rw [pf.hX_w_v ⟨v, hv⟩]; exact spec.hplaceWeight_nonneg _
      refine mul_le_mul_of_nonneg_left ?_ hw_nn
      have hrev_le : (r₂.rev.val : ℝ) ≤ (r₁.rev.val : ℝ) := by
        simp only [Fin.val_rev]
        have := r₁.isLt; have := r₂.isLt
        exact_mod_cast (by omega : 2 * pf.m + 1 - (r₂.val + 1) ≤ 2 * pf.m + 1 - (r₁.val + 1))
      linarith
    · -- Both lie in a scalar block, so both flag weights are `0`!
      have h0 : ∀ j : Fin (frameRank pf), frameBlockOfCol pf j ≠ frameSymBlockIdx pf →
          frameFlagWeight pf ⟨v, hv⟩ j = 0 := fun j hne => by
        unfold frameFlagWeight
        cases hcj : coldColEquiv pf j with
        | inl ki =>
          exfalso; apply hne
          change blockOfCoord pf.mfr.blockEquiv (coldColEquiv pf j) = frameSymBlockIdx pf
          rw [hcj]; rfl
        | inr _ => rfl
      rw [h0 j₁ (hb₁ ▸ hsym), h0 j₂ (hblk ▸ hb₁ ▸ hsym)]
  · rw [dite_eq_right hv]; exact le_rfl

/-- **Extended Total `eq:D5cold` Flag Charge Identity over ANY `V ⊇ pf.V_set`:**
summing `v.place.weight * (predictor M_coldFlag_v - predictor M_id)` over `v ∈ V` equals
`(Fintype.card pf.F_data.G : ℝ) * pf.frame.flagCharge a A`! -/
theorem sum_predictor_diff_coldFlag_over_V {spec : TwoBandSpec} {k_p : ℕ} (pf : PresentedFrame spec)
    (eP : Fin k_p ≃ pf.pres.ιP)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (L_pkt : Matrix (Fin k_p) (Fin (frameRank pf)) (𝓞 (EM spec.base pf.M)))
    (hL_pkt : ∀ i j, (L_pkt i j : EM spec.base pf.M) =
      (a (eP i) : EM spec.base pf.M) * pf.frame.rows (eP i) (coldColEquiv pf j))
    (bL : ℝ) (U : Fin (k_p + frameRank pf + frameRank pf) → ℝ)
    (t_block : Fin (coldNumBlocks pf) → ℝ)
    (V : Finset (FinPlace (EM spec.base pf.M))) (hV_sub : pf.V_set ⊆ V) :
    let r := frameRank pf
    let k_tot := k_p + r + r
    let L_tot := augmentedPacketMatrix L_pkt (A.submatrix (coldColEquiv pf) (coldColEquiv pf))
    let B_tot := augmentedWeights (r := r) (fun i => pf.X.B_pkt (eP i))
    let M_id : Matrix (Fin (k_tot + r)) (Fin (k_tot + r)) (𝓞 (EM spec.base pf.M)) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 (-L_tot) 0 1)
    let M_flag (v : FinPlace (EM spec.base pf.M)) : Matrix (Fin (k_tot + r)) (Fin (k_tot + r)) (𝓞 (EM spec.base pf.M)) :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks 1 (-L_tot) 0 (coldFlagMat pf v))
    let t : Fin r → ℝ := fun j => t_block (frameBlockOfCol pf j)
    let h_id : Fin (k_tot + r) → ℝ := Fin.addCases (motive := fun _ => ℝ) U t
    let h_flag (v : FinPlace (EM spec.base pf.M)) : Fin (k_tot + r) → ℝ :=
      Fin.addCases (motive := fun _ => ℝ) U (fun j => t j + coldFlagWeight pf v j)
    ∑ v ∈ V, v.place.weight *
        (predictor (M_flag v) (scaleX (EM spec.base pf.M) B_tot) bL (h_flag v) -
         predictor M_id (scaleX (EM spec.base pf.M) B_tot) bL h_id) =
      (Fintype.card pf.F_data.G : ℝ) * pf.frame.flagCharge a A := by
  intro r k_tot L_tot B_tot M_id M_flag t h_id h_flag
  rw [← Finset.sum_subset hV_sub]
  · rw [← Finset.sum_attach pf.V_set, ← Finset.sum_coe_sort_eq_attach pf.V_set]
    rw [← sum_predictor_diff_frame17_flag pf eP a A L_pkt hL_pkt bL U t_block]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pf.hX_n_v v]
    have hM : M_flag v.1 =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks 1 (-L_tot) 0 (frameFlagMat pf v.1)) := by
      dsimp only [M_flag, coldFlagMat]; rw [ite_eq_left v.2]
    have hh : h_flag v.1 =
        Fin.addCases (motive := fun _ => ℝ) U (fun j => t j + frameFlagWeight pf v j) := by
      dsimp only [h_flag, coldFlagWeight]; rw [dite_eq_left v.2]
    rw [hM, hh]
  · intro v _ hv
    have hM : M_flag v = M_id := by
      dsimp only [M_flag, M_id, coldFlagMat]; rw [ite_eq_right hv]
    have hh : h_flag v = h_id := by
      dsimp only [h_flag, h_id, coldFlagWeight]
      rw [dite_eq_right hv]
      congr 1; ext j; simp
    rw [hM, hh, sub_self, mul_zero]

end ColdFlatUnification

/-! ## Section 4 · Global Triportal Setup (`S_0`, Depths `t_h, U`, and Main-Term Sum) -/

section TriportalMaster

/-- Canonical period base band `[u_min / p, u_min)` for `v : FinPlace (EM spec.base pf.M)`. -/
def frameBaseBand {spec : TwoBandSpec} {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) : Band where
  lo := fsp.u_min / (v.resPrime.val : ℝ)
  hi := fsp.u_min
  pos := div_pos fsp.hu_min (Nat.cast_pos.mpr v.resPrime.property.pos)
  lt := div_lt_self fsp.hu_min (by exact_mod_cast v.resPrime.property.one_lt)

lemma frameBaseBand_period {spec : TwoBandSpec} {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) :
    Period v.resPrime (frameBaseBand fsp v) := by
  unfold Period frameBaseBand
  dsimp only
  have hp : (v.resPrime.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero
  field_simp [hp]

lemma frameBaseBand_hi_le {spec : TwoBandSpec} {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) :
    (frameBaseBand fsp v).hi ≤ fsp.u_min := le_rfl

/-- For any finite family of nonzero elements `fn : ι → K` in a number field `K`, there is a finite
prime set `S : Finset Nat.Primes` outside whose fiber every `v.abv (fn i) = 1`. -/
lemma exists_finset_primes_abv_eq_one {K : Type} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (fn : ι → K) (hne : ∀ i, fn i ≠ 0) :
    ∃ S : Finset Nat.Primes, ∀ (i : ι) (v : FinPlace K),
      v ∉ S.biUnion (fun p : Nat.Primes => pPlaces K p.val) → v.abv (fn i) = 1 := by
  let extFn : ι ⊕ ι → K := Sum.elim fn (fun i => (fn i)⁻¹)
  obtain ⟨C, hC_pos, hclear⟩ := exists_nat_clear_finite extFn
  let S : Finset Nat.Primes :=
    C.primeFactors.attach.image fun p => (⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩ : Nat.Primes)
  refine ⟨S, fun i v hv => ?_⟩
  have hndvd : ¬ v.resPrime.val ∣ C := by
    intro hdvd
    apply hv
    rw [Finset.mem_biUnion]
    have hmem_pf : v.resPrime.val ∈ C.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hdvd, hC_pos.ne'⟩
    refine ⟨v.resPrime, ?_, mem_pPlaces.mpr rfl⟩
    exact Finset.mem_image.mpr ⟨⟨v.resPrime.val, hmem_pf⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hC1 : v.abv (C : K) = 1 := finPlace_abv_natCast_eq_one_of_not_dvd v hndvd
  obtain ⟨z₁, hz₁⟩ := hclear (Sum.inl i)
  obtain ⟨z₂, hz₂⟩ := hclear (Sum.inr i)
  dsimp only [extFn, Sum.elim_inl, Sum.elim_inr] at hz₁ hz₂
  have hz₁_le : v.abv (z₁ : K) ≤ 1 := (FinPlace.isIntegral_iff _).mp z₁.2 v
  have hz₂_le : v.abv (z₂ : K) ≤ 1 := (FinPlace.isIntegral_iff _).mp z₂.2 v
  have hprod : (z₁ : K) * (z₂ : K) = (C : K) * (C : K) := by
    rw [hz₁, hz₂]
    have hinv : fn i * (fn i)⁻¹ = 1 := mul_inv_cancel₀ (hne i)
    calc (C : K) * fn i * ((C : K) * (fn i)⁻¹)
        = (C : K) * (C : K) * (fn i * (fn i)⁻¹) := by ring
      _ = (C : K) * (C : K) * 1 := by rw [hinv]
      _ = (C : K) * (C : K) := mul_one _
  have habv_prod : v.abv (z₁ : K) * v.abv (z₂ : K) = 1 := by
    rw [← map_mul, hprod, map_mul, hC1, mul_one]
  have hz₁_eq : v.abv (z₁ : K) = 1 := by
    nlinarith [v.abv.nonneg (z₁ : K), v.abv.nonneg (z₂ : K)]
  have h1 : v.abv (z₁ : K) = v.abv (C : K) * v.abv (fn i) := by
    rw [hz₁, map_mul]
  rw [hz₁_eq, hC1, one_mul] at h1
  exact h1.symm

/-- **Finite Small-Prime Set `S_0` (`exists_framePortal_S0`):**
covers `pf.S_P`, all primes `p ≤ fsp.u_max / fsp.u_min`, and all finite places where any
`g (a p_idx)` or `g (pf.mfr.D_piece (eG g) c₀)` has `v.abv ≠ 1`. -/
theorem exists_framePortal_S0 {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0) :
    ∃ S_0 : Finset Nat.Primes,
      pf.S_P ⊆ S_0 ∧
      (∀ p : Nat.Primes, (p.val : ℝ) ≤ fsp.u_max / fsp.u_min → p ∈ S_0) ∧
      (∀ (S : Finset Nat.Primes), S_0 ⊆ S →
        let V := S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val)
        (∀ (p_idx : pf.pres.ιP) (g : Gal(EM spec.base pf.M / ℚ)) (v : FinPlace (EM spec.base pf.M)),
          v ∉ V → v.abv (g (a p_idx : EM spec.base pf.M)) = 1) ∧
        (∀ (g : Gal(EM spec.base pf.M / ℚ)) (c₀ : Fin pf.q.N) (v : FinPlace (EM spec.base pf.M)),
          v ∉ V →
            v.abv (g (pf.mfr.D_piece (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) c₀)) = 1)) := by
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  let M_rat : ℕ := Nat.ceil (fsp.u_max / fsp.u_min)
  let S_rat : Finset Nat.Primes :=
    ((Finset.Icc 0 M_rat).filter Nat.Prime).attach.image fun p =>
      (⟨p.1, (Finset.mem_filter.mp p.2).2⟩ : Nat.Primes)
  let fn : pf.pres.ιP ⊕ (Gal(EM spec.base pf.M / ℚ) × Fin pf.q.N) → EM spec.base pf.M :=
    Sum.elim (fun p_idx => (a p_idx : EM spec.base pf.M)) (fun gc => pf.mfr.D_piece (eG gc.1) gc.2)
  have hfn_ne : ∀ x, fn x ≠ 0 := by
    rintro (p_idx | ⟨g, c₀⟩)
    · exact RingOfIntegers.coe_ne_zero_iff.mpr (ha_ne p_idx)
    · exact pf.mfr.hD_piece_ne (eG g) c₀
  obtain ⟨S_abv, hS_abv⟩ := exists_finset_primes_abv_eq_one fn hfn_ne
  let S_0 : Finset Nat.Primes := pf.S_P ∪ S_rat ∪ S_abv
  refine ⟨S_0, Finset.subset_union_left.trans Finset.subset_union_left, ?_, ?_⟩
  · intro p hp
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    have hp_le : p.val ≤ M_rat := by
      have h1 : (p.val : ℝ) ≤ (M_rat : ℝ) := hp.trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hmem : p.val ∈ (Finset.Icc 0 M_rat).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp_le⟩, p.property⟩
    exact Finset.mem_image.mpr ⟨⟨p.val, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  · intro S hS_sub V
    have hV_abv : S_abv.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val) ⊆ V :=
      Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_union_right.trans hS_sub)
    constructor
    · intro p_idx g v hv
      exact abv_gal_eq_one_of_primes S_abv (a p_idx : EM spec.base pf.M)
        (fun w hw => hS_abv (Sum.inl p_idx) w hw) g v (fun hmem => hv (hV_abv hmem))
    · intro g c₀ v hv
      exact abv_gal_eq_one_of_primes S_abv (pf.mfr.D_piece (eG g) c₀)
        (fun w hw => hS_abv (Sum.inr (g, c₀)) w hw) g v (fun hmem => hv (hV_abv hmem))

/-- **Concrete Triportal Depths `t_h` and Top `U` (`exists_framePortal_depths`):**
for any finite set `V_0` of finite places with period refinements `(K_p, S_max, D_k, pieceAt)`,
constructs block depths `t_h` and top `U > 0` satisfying:
- `0 ≤ t_h blk - pf.X.delta (eB blk)` and `0 ≤ t_h (yBlock j) + w_y j ≤ U` for all `v ∈ V_0`,
- `Antitone` in `coldColEquiv` order for base, shifted, and every `v ∈ V_0` flag depth profile,
- ALL `hgap_U` and `hgap_blocks` inequalities of `PortalOverlap.thm_B4_triportal` across all `v ∈ V_0`! -/
theorem exists_framePortal_depths {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearSym : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C_clear : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (V_0 : Finset (FinPlace (EM spec.base pf.M)))
    (K_p S_max : FinPlace (EM spec.base pf.M) → ℕ)
    (D_k : ∀ v, Fin (K_p v) → Band)
    (pieceAt : ∀ v, Fin (K_p v) → Fin (S_max v + 1) → Option (Fin fsp.N_part)) :
    ∃ (t_h : Fin (frameNumBlocks pf) → ℝ) (U : ℝ),
      0 < U ∧
      (∀ blk : Fin (frameNumBlocks pf),
        pf.X.delta (pf.mfr.blockEquiv blk) ≤ t_h blk ∧ 0 ≤ t_h blk ∧ t_h blk ≤ U) ∧
      Antitone (fun j : Fin (frameRank pf) => t_h (frameBlockOfCol pf j)) ∧
      Antitone (fun j : Fin (frameRank pf) =>
        t_h (frameBlockOfCol pf j) - pf.X.delta (pf.mfr.blockEquiv (frameBlockOfCol pf j))) ∧
      (∀ v ∈ V_0, Antitone (fun j : Fin (frameRank pf) =>
        t_h (frameBlockOfCol pf j) + coldFlagWeight pf v j)) ∧
      (∀ v ∈ V_0, ∀ j : Fin (frameTotalRank pf),
        0 ≤ t_h (frameYBlock pf j) + frameFlagWeightsFlat fsp v j ∧
        t_h (frameYBlock pf j) + frameFlagWeightsFlat fsp v j ≤ U) ∧
      (∀ v ∈ V_0, ∀ (m : Fin (K_p v)) (blk : Fin (frameNumBlocks pf)),
        let reqL := framePortalReqLead fsp a ha_int hclearR v (pieceAt v) m blk
        let hIndL := (framePortal_triportal_hyps fsp a ha_ne ha_int hC hclearSym hclearR v (pieceAt v) m).2.2.2.2.2.2.2.2.2.2.2.2 blk
        localColengthVal reqL hIndL (fun _ => 1) (fun _ => one_ne_zero) ≤ (D_k v m).lo * U ∧
        ∀ jh : Fin (frameBlocks fsp blk).rank,
          localColengthVal reqL hIndL (fun _ => 1) (fun _ => one_ne_zero) +
            (D_k v m).lo * (t_h blk + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp blk jh).1) ≤
            (D_k v m).lo * U) ∧
      (∀ v ∈ V_0, ∀ (m : Fin (K_p v)) (h₁ h₂ : Fin (frameNumBlocks pf)), h₁ < h₂ →
        let reqL2 := framePortalReqLead fsp a ha_int hclearR v (pieceAt v) m h₂
        let hIndL2 := (framePortal_triportal_hyps fsp a ha_ne ha_int hC hclearSym hclearR v (pieceAt v) m).2.2.2.2.2.2.2.2.2.2.2.2 h₂
        ∀ j₁ : Fin (frameBlocks fsp h₁).rank,
          localColengthVal reqL2 hIndL2 (fun _ => 1) (fun _ => one_ne_zero) ≤
            (D_k v m).lo * (t_h h₁ + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp h₁ j₁).1) ∧
          ∀ j₂ : Fin (frameBlocks fsp h₂).rank,
            localColengthVal reqL2 hIndL2 (fun _ => 1) (fun _ => one_ne_zero) +
              (D_k v m).lo * (t_h h₂ + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp h₂ j₂).1) ≤
              (D_k v m).lo * (t_h h₁ + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp h₁ j₁).1)) := by
  let W_max : ℝ := ∑ v ∈ V_0, ∑ j : Fin (frameTotalRank pf), |frameFlagWeightsFlat fsp v j|
  let Δ_max : ℝ := ∑ blk : Fin (frameNumBlocks pf), |pf.X.delta (pf.mfr.blockEquiv blk)|
  let L_term (v : FinPlace (EM spec.base pf.M)) (m : Fin (K_p v)) (blk : Fin (frameNumBlocks pf)) : ℝ :=
    let reqL := framePortalReqLead fsp a ha_int hclearR v (pieceAt v) m blk
    let hIndL := (framePortal_triportal_hyps fsp a ha_ne ha_int hC hclearSym hclearR v (pieceAt v) m).2.2.2.2.2.2.2.2.2.2.2.2 blk
    |localColengthVal reqL hIndL (fun _ => 1) (fun _ => one_ne_zero)| / (D_k v m).lo
  let L_max : ℝ := ∑ v ∈ V_0, ∑ m : Fin (K_p v), ∑ blk : Fin (frameNumBlocks pf), L_term v m blk
  have hW_nn : 0 ≤ W_max :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΔ_nn : 0 ≤ Δ_max := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL_term_nn : ∀ v m blk, 0 ≤ L_term v m blk :=
    fun v m _ => div_nonneg (abs_nonneg _) (D_k v m).pos.le
  have hL_nn : 0 ≤ L_max :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun blk _ => hL_term_nn v m blk
  have hW_bd : ∀ v ∈ V_0, ∀ j : Fin (frameTotalRank pf), |frameFlagWeightsFlat fsp v j| ≤ W_max :=
    fun v hv j =>
      (Finset.single_le_sum (f := fun j' : Fin (frameTotalRank pf) => |frameFlagWeightsFlat fsp v j'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (f := fun v' : FinPlace (EM spec.base pf.M) => ∑ j' : Fin (frameTotalRank pf), |frameFlagWeightsFlat fsp v' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hv)
  have hΔ_bd : ∀ blk : Fin (frameNumBlocks pf), |pf.X.delta (pf.mfr.blockEquiv blk)| ≤ Δ_max :=
    fun blk => Finset.single_le_sum
      (f := fun blk' : Fin (frameNumBlocks pf) => |pf.X.delta (pf.mfr.blockEquiv blk')|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ blk)
  have hL_bd : ∀ v ∈ V_0, ∀ (m : Fin (K_p v)) (blk : Fin (frameNumBlocks pf)),
      let reqL := framePortalReqLead fsp a ha_int hclearR v (pieceAt v) m blk
      let hIndL := (framePortal_triportal_hyps fsp a ha_ne ha_int hC hclearSym hclearR v (pieceAt v) m).2.2.2.2.2.2.2.2.2.2.2.2 blk
      localColengthVal reqL hIndL (fun _ => 1) (fun _ => one_ne_zero) ≤ (D_k v m).lo * L_max := by
    intro v hv m blk reqL hIndL
    have hle1 : L_term v m blk ≤ L_max :=
      (Finset.single_le_sum (f := fun blk' => L_term v m blk') (fun blk' _ => hL_term_nn v m blk') (Finset.mem_univ blk)).trans <|
      (Finset.single_le_sum (f := fun m' => ∑ blk', L_term v m' blk')
        (fun m' _ => Finset.sum_nonneg fun blk' _ => hL_term_nn v m' blk') (Finset.mem_univ m)).trans <|
      Finset.single_le_sum (f := fun v' => ∑ m', ∑ blk', L_term v' m' blk')
        (fun v' _ => Finset.sum_nonneg fun m' _ => Finset.sum_nonneg fun blk' _ => hL_term_nn v' m' blk') hv
    have hle2 : |localColengthVal reqL hIndL (fun _ => 1) (fun _ => one_ne_zero)| ≤ (D_k v m).lo * L_max :=
      (div_le_iff₀' (D_k v m).pos).mp hle1
    exact (le_abs_self _).trans hle2
  let step : ℝ := 1 + 2 * W_max + 2 * Δ_max + L_max
  have hstep_pos : 0 < step := by dsimp only [step]; linarith
  let t_h : Fin (frameNumBlocks pf) → ℝ := fun blk =>
    ((frameNumBlocks pf - blk.val : ℕ) : ℝ) * step
  let U : ℝ := ((frameNumBlocks pf + 1 : ℕ) : ℝ) * step
  have hU_pos : 0 < U := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hstep_pos
  have ht_ge_step : ∀ blk : Fin (frameNumBlocks pf), step ≤ t_h blk := fun blk => by
    dsimp only [t_h]
    have h1 : (1 : ℝ) ≤ ((frameNumBlocks pf - blk.val : ℕ) : ℝ) := by
      have := blk.isLt; exact_mod_cast (by omega : 1 ≤ frameNumBlocks pf - blk.val)
    nlinarith
  have ht_le_U_sub : ∀ blk : Fin (frameNumBlocks pf), t_h blk + step ≤ U := fun blk => by
    dsimp only [t_h, U]
    have hle : ((frameNumBlocks pf - blk.val : ℕ) : ℝ) + 1 ≤ ((frameNumBlocks pf + 1 : ℕ) : ℝ) := by
      have := blk.isLt
      exact_mod_cast (by omega : frameNumBlocks pf - blk.val + 1 ≤ frameNumBlocks pf + 1)
    nlinarith
  have ht_gap : ∀ {h₁ h₂ : Fin (frameNumBlocks pf)}, h₁ < h₂ → t_h h₂ + step ≤ t_h h₁ := by
    intro h₁ h₂ hlt
    dsimp only [t_h]
    have hlt_val : h₁.val < h₂.val := hlt
    have h1 := h₁.isLt; have h2 := h₂.isLt
    have hle : ((frameNumBlocks pf - h₂.val : ℕ) : ℝ) + 1 ≤ ((frameNumBlocks pf - h₁.val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : frameNumBlocks pf - h₂.val + 1 ≤ frameNumBlocks pf - h₁.val)
    nlinarith
  have hblk_mono : Monotone (frameBlockOfCol pf) := by
    intro j₁ j₂ hle
    by_contra hlt
    have hgt : frameBlockOfCol pf j₂ < frameBlockOfCol pf j₁ := lt_of_not_ge hlt
    have hlt_col : j₂.val < frameBlockStart pf (frameBlockOfCol pf j₁) :=
      (blockOfCoord_coldColEquiv_lt_iff pf (frameBlockOfCol pf j₁) j₂).mp hgt
    have hge_col : frameBlockStart pf (frameBlockOfCol pf j₁) ≤ j₁.val := by
      by_contra hlt1
      have h1 := (blockOfCoord_coldColEquiv_lt_iff pf (frameBlockOfCol pf j₁) j₁).mpr (not_le.mp hlt1)
      exact lt_irrefl _ h1
    have hval : j₁.val ≤ j₂.val := hle
    omega
  refine ⟨t_h, U, hU_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Bounds on `t_h`
    intro blk
    have hδ := (le_abs_self _).trans (hΔ_bd blk)
    refine ⟨?_, ?_, ?_⟩ <;> linarith [ht_ge_step blk, ht_le_U_sub blk]
  · -- Antitone `t_h (frameBlockOfCol j)`
    intro j₁ j₂ hle
    dsimp only
    rcases eq_or_lt_of_le (hblk_mono hle) with heq | hlt
    · rw [heq]
    · linarith [ht_gap hlt]
  · -- Antitone `t_h - δ`
    intro j₁ j₂ hle
    dsimp only
    rcases eq_or_lt_of_le (hblk_mono hle) with heq | hlt
    · rw [heq]
    · have h1 := abs_le.mp (hΔ_bd (frameBlockOfCol pf j₁))
      have h2 := abs_le.mp (hΔ_bd (frameBlockOfCol pf j₂))
      linarith [ht_gap hlt]
  · -- Antitone `t_h + coldFlagWeight`
    intro v hv j₁ j₂ hle
    dsimp only
    rcases eq_or_lt_of_le (hblk_mono hle) with heq | hlt
    · rw [heq]
      linarith [coldFlagWeight_antitone_on_block pf v heq hle]
    · have hw1 := abs_le.mp (hW_bd v hv (coldToFlatEquiv pf j₁))
      have hw2 := abs_le.mp (hW_bd v hv (coldToFlatEquiv pf j₂))
      rw [coldFlagWeight_eq_flat fsp v j₁, coldFlagWeight_eq_flat fsp v j₂]
      linarith [ht_gap hlt]
  · -- `0 ≤ t_h + w_y ≤ U`
    intro v hv j
    have hw := abs_le.mp (hW_bd v hv j)
    refine ⟨?_, ?_⟩ <;> linarith [ht_ge_step (frameYBlock pf j), ht_le_U_sub (frameYBlock pf j)]
  · -- `hgap_U`
    intro v hv m blk reqL hIndL
    have hL := hL_bd v hv m blk
    have hlo_pos : 0 < (D_k v m).lo := (D_k v m).pos
    refine ⟨?_, fun jh => ?_⟩
    · have hLU : L_max ≤ U := by linarith [ht_ge_step blk, ht_le_U_sub blk]
      exact hL.trans (mul_le_mul_of_nonneg_left hLU hlo_pos.le)
    · have hw := abs_le.mp (hW_bd v hv (frameFlatBlockEquiv fsp blk jh).1)
      have hU_gap : L_max + (t_h blk + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp blk jh).1) ≤ U := by
        linarith [ht_le_U_sub blk]
      nlinarith
  · -- `hgap_blocks`
    intro v hv m h₁ h₂ hlt reqL2 hIndL2 j₁
    have hL := hL_bd v hv m h₂
    have hlo_pos : 0 < (D_k v m).lo := (D_k v m).pos
    have hw₁ := abs_le.mp (hW_bd v hv (frameFlatBlockEquiv fsp h₁ j₁).1)
    refine ⟨?_, fun j₂ => ?_⟩
    · have hgap1 : L_max ≤ t_h h₁ + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp h₁ j₁).1 := by
        linarith [ht_ge_step h₁]
      exact hL.trans (mul_le_mul_of_nonneg_left hgap1 hlo_pos.le)
    · have hw₂ := abs_le.mp (hW_bd v hv (frameFlatBlockEquiv fsp h₂ j₂).1)
      have hgap2 : L_max + (t_h h₂ + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp h₂ j₂).1) ≤
          t_h h₁ + frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp h₁ j₁).1 := by
        linarith [ht_gap hlt]
      nlinarith

/-- **Global Triportal Main-Term Lower Bound (`sum_triportal_main_ge`):**
summing the exact `PortalOverlap.thm_B4_triportal` capacity gain
`Π_v = (∑ blk, t_h blk * B_h v blk + D_v_h v blk) - D_mult_v - C_v_sum`
weighted by `v.place.weight` over `V_all = S.biUnion pPlaces` (for any `S ⊇ S_0`) recovers
`pivot + pf.X.volume - (pf.X.D_mult_int - ∑ i, pf.X.R_pkt i * meanLogScale a i) - ∑ i, pf.X.C_pkt i`! -/
theorem sum_triportal_main_ge {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearSym : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C_clear : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (S : Finset Nat.Primes) (hSP_sub : pf.S_P ⊆ S)
    (hS_ratio : ∀ p : Nat.Primes, (p.val : ℝ) ≤ fsp.u_max / fsp.u_min → p ∈ S)
    (hcov_a : ∀ (p_idx : pf.pres.ιP) (g : Gal(EM spec.base pf.M / ℚ)) (v : FinPlace (EM spec.base pf.M)),
      v ∉ S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val) → v.abv (g (a p_idx : EM spec.base pf.M)) = 1)
    (hcov_D : ∀ (g : Gal(EM spec.base pf.M / ℚ)) (c₀ : Fin pf.q.N) (v : FinPlace (EM spec.base pf.M)),
      v ∉ S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val) →
        v.abv (g (pf.mfr.D_piece (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) c₀)) = 1)
    (D₀ : FinPlace (EM spec.base pf.M) → Band)
    (hD₀ : ∀ v, Period v.resPrime (D₀ v)) (hD₀_le : ∀ v, (D₀ v).hi ≤ fsp.u_min)
    (K_p S_max : FinPlace (EM spec.base pf.M) → ℕ)
    (D_k : ∀ v, Fin (K_p v) → Band)
    (pieceAt : ∀ v, Fin (K_p v) → Fin (S_max v + 1) → Option (Fin fsp.N_part))
    (hD_disj : ∀ v, Pairwise fun k₁ k₂ => Disjoint (D_k v k₁ : Set ℝ) (D_k v k₂ : Set ℝ))
    (hD_union : ∀ v, (⋃ m : Fin (K_p v), (D_k v m : Set ℝ)) = (D₀ v : Set ℝ))
    (hgt_Smax : ∀ v (m : Fin (K_p v)) (s : ℕ), S_max v < s →
      ∀ u ∈ (D_k v m : Set ℝ), ∀ i : Fin fsp.N_part, (v.resPrime.val : ℝ) ^ s * u ∉ (fsp.part.piece i : Set ℝ))
    (hpieceAt : ∀ v (m : Fin (K_p v)) (s : Fin (S_max v + 1)),
      match pieceAt v m s with
      | some i => ∀ u ∈ (D_k v m : Set ℝ), (v.resPrime.val : ℝ) ^ s.val * u ∈ (fsp.part.piece i : Set ℝ)
      | none => ∀ u ∈ (D_k v m : Set ℝ), ∀ i : Fin fsp.N_part, (v.resPrime.val : ℝ) ^ s.val * u ∉ (fsp.part.piece i : Set ℝ))
    (hfold_len : ∀ v (f : Fin fsp.N_part → ℝ),
      ∑ m : Fin (K_p v), (D_k v m).len * ∑ s : Fin (S_max v + 1), (pieceAt v m s).elim 0 f =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).len * f i)
    (hfold_width : ∀ v (f : Fin fsp.N_part → ℝ),
      ∑ m : Fin (K_p v), (D_k v m).width *
          ∑ s : Fin (S_max v + 1), ((v.resPrime.val : ℝ) ^ s.val)⁻¹ * (pieceAt v m s).elim 0 f =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).width * f i)
    (instLO : ∀ v, LinearOrder (Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ)))
    (t_h : Fin (frameNumBlocks pf) → ℝ) :
    let V_all : Finset (FinPlace (EM spec.base pf.M)) :=
      S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val)
    let L_row := L_pkt_flat a ha_int
    let B_h (v : FinPlace (EM spec.base pf.M)) (blk : Fin (frameNumBlocks pf)) : ℝ :=
      ∑ m : Fin (K_p v), (totalOrder (framePortalReqLead fsp a ha_int hclearR v (pieceAt v) m blk) : ℝ) * (D_k v m).len
    let D_v_h (v : FinPlace (EM spec.base pf.M)) (blk : Fin (frameNumBlocks pf)) : ℝ :=
      ∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
        localColength (framePortalReqLead fsp a ha_int hclearR v (pieceAt v) m blk)
          ((framePortal_triportal_hyps fsp a ha_ne ha_int hC hclearSym hclearR v (pieceAt v) m).2.2.2.2.2.2.2.2.2.2.2.2 blk)
          (fun j => u * frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp blk j).1) * u⁻¹ ∂logHaar
    let D_mult_v (v : FinPlace (EM spec.base pf.M)) : ℝ :=
      ∑ m : Fin (K_p v), (D_k v m).width *
        ∑ τ ∈ framePortalSChg pf v (S_max v), ((v.resPrime.val : ℝ) ^ τ.1)⁻¹ *
          ∑ idx : Fin (framePortalBTop fsp),
            (valDomainOC v.resPrime).val
              (filteredRowDet (fun x y : {x : (_ : Fin (Fintype.card pf.pres.ιP)) ×
                  (Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ)) //
                  (reqGr (framePortalReqI fsp v (pieceAt v) m) L_row (frameFlagMatInvFlat pf v)).slot x = τ ∧
                  idx.1 + 1 ≤ (reqGr (framePortalReqI fsp v (pieceAt v) m) L_row (frameFlagMatInvFlat pf v)).order x} =>
                evOC (p := v.resPrime) (K := EM spec.base pf.M) τ.1 τ.2
                  (framePortalMChg fsp a hclearR v (pieceAt v) m x.1 y.1)))
    let C_v_sum (v : FinPlace (EM spec.base pf.M)) : ℝ :=
      ∑ j : Fin (Fintype.card pf.pres.ιP), ∑ m : Fin (K_p v), (D_k v m).width *
        @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (instLO v)
          (framePortalReqI fsp v (pieceAt v) m j).slot
          (fun a => ((framePortalReqI fsp v (pieceAt v) m j).order a : ℝ))
    (∑ v ∈ V_all, v.place.weight) *
        (∑ blk : Fin (frameNumBlocks pf), t_h blk * pf.X.price (pf.mfr.blockEquiv blk)) +
      pf.X.volume -
      (pf.X.D_mult_int - ∑ p_idx : pf.pres.ιP,
        pf.X.R_pkt p_idx * SymTransferInputs.FiniteFrame.meanLogScale a p_idx) -
      (∑ p_idx : pf.pres.ιP, pf.X.C_pkt p_idx) ≤
    ∑ v ∈ V_all, v.place.weight *
      ((∑ blk : Fin (frameNumBlocks pf), (t_h blk * B_h v blk + D_v_h v blk)) -
        D_mult_v v - C_v_sum v) := by
  intro V_all L_row B_h D_v_h D_mult_v C_v_sum
  -- Independence for scalar leading requests at every `(v, h, m)`
  have hIndSc : ∀ v (h : pf.pres.ιH) (m : Fin (K_p v)),
      ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).scaleNat C_clear).Indep :=
    fun v h m => (framePortal_reqLead_sc_bridge fsp a ha_ne ha_int hC hclearR v (pieceAt v) m h).2.1
  -- Step 1: Rewrite `∑ blk, D_v_h v blk - D_mult_v v` using `framePortal_reqLead_{sym,sc}_bridge`,
  -- `framePortal_D_mult_v_eq`, and `framePortal_C_shift_cancel`!
  have hDv_sub : ∀ v : FinPlace (EM spec.base pf.M),
      (∑ blk : Fin (frameNumBlocks pf), D_v_h v blk) - D_mult_v v =
        (((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
            localColength (symLeadReq fsp v hclearSym (pieceAt v) m)
              (symLeadReq_indep fsp v hC hclearSym (pieceAt v) m)
              (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
              u⁻¹ ∂logHaar) -
          (valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
            ∑ m : Fin (K_p v), (D_k v m).width *
              ∑ x : (Fin (S_max v + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
                ((symLeadReq fsp v hclearSym (pieceAt v) m).order x : ℝ) *
                  ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclearSym (pieceAt v) m).slot x).1)⁻¹) +
         ∑ h : pf.pres.ιH,
          ((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
              localColength ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).scaleNat C_clear)
                (hIndSc v h m) (fun _ => (0 : ℝ)) * u⁻¹ ∂logHaar) -
            (valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
              ∑ m : Fin (K_p v), (D_k v m).width *
                ∑ x : Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
                  ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).order x : ℝ) *
                    ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).slot x).1)⁻¹)) -
        D_mult_arith fsp a v := by
    intro v
    have hDsum : ∑ blk : Fin (frameNumBlocks pf), D_v_h v blk =
        (∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
          localColength (symLeadReq fsp v hclearSym (pieceAt v) m)
            (symLeadReq_indep fsp v hC hclearSym (pieceAt v) m)
            (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
            u⁻¹ ∂logHaar) +
        ∑ h : pf.pres.ιH, ∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
          localColength ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).scaleNat C_clear)
            (hIndSc v h m) (fun _ => (0 : ℝ)) * u⁻¹ ∂logHaar := by
      rw [← Equiv.sum_comp pf.mfr.blockEquiv.symm, Fintype.sum_option]
      congr 1
      · refine Finset.sum_congr rfl fun m _ => ?_
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
        congr 1
        exact (framePortal_reqLead_sym_bridge fsp a ha_ne ha_int hC hclearSym hclearR v (pieceAt v) m).2.2 _ u
      · refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => ?_
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
        congr 1
        exact (framePortal_reqLead_sc_bridge fsp a ha_ne ha_int hC hclearR v (pieceAt v) m h).2.2.2 _ (hIndSc v h m) u
    have hDmult := framePortal_D_mult_v_eq fsp a ha_ne ha_int hC hclearR v (D_k v) (pieceAt v) (hfold_width v)
    have hCsh := framePortal_C_shift_cancel fsp hclearSym v (D_k v) (pieceAt v) (hfold_width v)
    dsimp only [D_mult_v]
    rw [hDsum, hDmult, hCsh, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  -- Step 2: Expand the RHS into the 4 global pieces and match each piece!
  have hRHS_split :
      (∑ v ∈ V_all, v.place.weight *
        ((∑ blk : Fin (frameNumBlocks pf), (t_h blk * B_h v blk + D_v_h v blk)) -
          D_mult_v v - C_v_sum v)) =
      (∑ v ∈ V_all, v.place.weight) *
          (∑ blk : Fin (frameNumBlocks pf), t_h blk * pf.X.price (pf.mfr.blockEquiv blk)) +
        (∑ v ∈ V_all, v.place.weight *
          (((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
              localColength (symLeadReq fsp v hclearSym (pieceAt v) m)
                (symLeadReq_indep fsp v hC hclearSym (pieceAt v) m)
                (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
                u⁻¹ ∂logHaar) -
            (valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
              ∑ m : Fin (K_p v), (D_k v m).width *
                ∑ x : (Fin (S_max v + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
                  ((symLeadReq fsp v hclearSym (pieceAt v) m).order x : ℝ) *
                    ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclearSym (pieceAt v) m).slot x).1)⁻¹) +
           ∑ h : pf.pres.ιH,
            ((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
                localColength ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).scaleNat C_clear)
                  (hIndSc v h m) (fun _ => (0 : ℝ)) * u⁻¹ ∂logHaar) -
              (valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
                ∑ m : Fin (K_p v), (D_k v m).width *
                  ∑ x : Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
                    ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).order x : ℝ) *
                      ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).slot x).1)⁻¹))) -
        (∑ v ∈ V_all, v.place.weight * D_mult_arith fsp a v) -
        (∑ v ∈ V_all, v.place.weight * C_v_sum v) := by
    have hterm : ∀ v ∈ V_all,
        v.place.weight *
          ((∑ blk : Fin (frameNumBlocks pf), (t_h blk * B_h v blk + D_v_h v blk)) -
            D_mult_v v - C_v_sum v) =
        v.place.weight * (∑ blk : Fin (frameNumBlocks pf), t_h blk * pf.X.price (pf.mfr.blockEquiv blk)) +
        v.place.weight *
          (((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
              localColength (symLeadReq fsp v hclearSym (pieceAt v) m)
                (symLeadReq_indep fsp v hC hclearSym (pieceAt v) m)
                (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
                u⁻¹ ∂logHaar) -
            (valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
              ∑ m : Fin (K_p v), (D_k v m).width *
                ∑ x : (Fin (S_max v + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
                  ((symLeadReq fsp v hclearSym (pieceAt v) m).order x : ℝ) *
                    ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclearSym (pieceAt v) m).slot x).1)⁻¹) +
           ∑ h : pf.pres.ιH,
            ((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
                localColength ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).scaleNat C_clear)
                  (hIndSc v h m) (fun _ => (0 : ℝ)) * u⁻¹ ∂logHaar) -
              (valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
                ∑ m : Fin (K_p v), (D_k v m).width *
                  ∑ x : Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
                    ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).order x : ℝ) *
                      ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).slot x).1)⁻¹)) -
        v.place.weight * D_mult_arith fsp a v -
        v.place.weight * C_v_sum v := fun v _ => by
      have hB : ∀ blk : Fin (frameNumBlocks pf), B_h v blk = pf.X.price (pf.mfr.blockEquiv blk) :=
        fun blk => framePortal_B_h_eq fsp a ha_ne ha_int hC hclearSym hclearR v (D_k v) (pieceAt v) (hfold_len v) blk
      rw [Finset.sum_add_distrib]
      have hBsum : (∑ blk : Fin (frameNumBlocks pf), t_h blk * B_h v blk) =
          ∑ blk : Fin (frameNumBlocks pf), t_h blk * pf.X.price (pf.mfr.blockEquiv blk) :=
        Finset.sum_congr rfl fun blk _ => by rw [hB blk]
      rw [hBsum]
      have hdv := hDv_sub v
      have hrearr :
          (∑ blk : Fin (frameNumBlocks pf), t_h blk * pf.X.price (pf.mfr.blockEquiv blk)) +
            (∑ blk : Fin (frameNumBlocks pf), D_v_h v blk) - D_mult_v v - C_v_sum v =
          (∑ blk : Fin (frameNumBlocks pf), t_h blk * pf.X.price (pf.mfr.blockEquiv blk)) +
            ((∑ blk : Fin (frameNumBlocks pf), D_v_h v blk) - D_mult_v v) - C_v_sum v := by ring
      rw [hrearr, hdv]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_mul]
  rw [hRHS_split]
  have hvol := volume_le_sum_localColength fsp pf.hX_qSqInt hC hclearSym S hSP_sub hS_ratio
    D₀ hD₀ hD₀_le K_p S_max D_k pieceAt hD_disj hD_union hgt_Smax hpieceAt hfold_width hIndSc
  have hDmult_glob := frame_product_formula_D_mult fsp a V_all hcov_a hcov_D
  have hC_glob := framePortal_C_v_sum_global fsp S hSP_sub hS_ratio D₀ hD₀ hD₀_le K_p S_max D_k
    pieceAt hD_disj hD_union hgt_Smax hpieceAt instLO
  dsimp only [V_all, C_v_sum] at hvol hDmult_glob hC_glob ⊢
  linarith [hvol, hDmult_glob, hC_glob]

end TriportalMaster

end TwoBand.Volume
