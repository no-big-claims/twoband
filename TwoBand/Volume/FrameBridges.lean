import TwoBand.Core.PresentedFrame
import TwoBand.Volume.SymLocalVolume
import TwoBand.Volume.NeutralSub
import TwoBand.Archimedean.Main
import TwoBand.Jets.PortalOverlap

/-!
# Bridge 3A · Concrete Frame Bridges for Generic `TwoBandSpec`

Bridges `TwoBand.Core.PresentedFrame` to the volume, archimedean, and jet-portal
machinery required by Bridge 3B (`TwoBand.Volume.CalibratedGraphs`):

1. **Section 1 · Common `SlotPartition`, Natural-Number Orders, Maximal Leaf Band Lists,
   and Period Refinement**:
   - Integrality (`ℕ`-valuedness) of `d_leaf`, `q_pkt`, `q_sc`;
   - Common disjoint `FrameSlotPartition pf` with exact `R_slot`, `B_slot`, `R2_slot` sums;
   - Maximal non-touching reciprocal band lists `leafBandPieces` with exact archimedean bridge
     `A_avg_leafBandPieces` via `galEMEquivF_conjAut`;
   - Period-folded refinement `exists_period_refinement` with exact `.len` and `.width` folding.
2. **Section 2 · `galEMEquivF` Place Compatibilities & Global Contact Identity (`C_slot = ∑_v n_v C_v`)**.
3. **Section 3 · `AdmissibleBlock` Family `frameBlocks`, `HalfMassStable`, and Local Volume Bridge**.
4. **Section 4 · Integral Graph Triangularization (`htri`, Portal `M_chg`) & Global Product Formula**.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open scoped BigOperators Classical Matrix Polynomial Real Topology OAI.NumberTheory.Beal.Jets
open Filter MeasureTheory NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Profile
open TwoBand.Height TwoBand.Core TwoBand.Jets

local instance {p : Nat.Primes} : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨fun hu => by
    have h1 : ‖((p.val : OC p) : ℂ_[p])‖ = 1 :=
      OAI.NumberTheory.Transcendence.Arith.Local.isUnit_iff_norm.mp hu
    have h2 : ((p.val : OC p) : ℂ_[p]) = (p.val : ℂ_[p]) := map_natCast (OC p).subtype p.val
    rw [h2] at h1
    exact (OAI.NumberTheory.Transcendence.Arith.Local.norm_p_lt_one p.val ℂ_[p]).ne h1⟩

/-! ## Section 1 · Common `SlotPartition`, Natural-Number Orders, Maximal Leaf Band Lists, and Period Refinement -/

section Section1

variable {spec : TwoBandSpec}

/-! ### 1.1 Natural-Number Orders (`d_leaf`, `q_pkt`, `q_sc`) -/

/-- Every leaf indicator `pf.pres.d_leaf j l g u` lies in `{0, 1}`. -/
theorem d_leaf_isNat (pf : PresentedFrame spec)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (g : pf.F_data.G) (u : ℝ) :
    ∃ d : ℕ, d ≤ 1 ∧ pf.pres.d_leaf j l g u = (d : ℝ) := by
  rcases (pf.pres.hleaf_spec j l).2 g u with h0 | h1
  · exact ⟨0, by omega, by simpa using h0⟩
  · exact ⟨1, by omega, by simpa using h1⟩

/-- Every packet order `pf.pres.q_pkt j g u` is a natural number. -/
theorem q_pkt_isNat (pf : PresentedFrame spec)
    (j : pf.pres.ιP) (g : pf.F_data.G) (u : ℝ) :
    ∃ m : ℕ, pf.pres.q_pkt j g u = (m : ℝ) := by
  have hex : ∀ l : Fin pf.pres.D.numLeaves, ∃ d : ℕ, pf.pres.d_leaf j l g u = (d : ℝ) := fun l => by
    obtain ⟨d, _, hd⟩ := d_leaf_isNat pf j l g u
    exact ⟨d, hd⟩
  choose d hd using hex
  refine ⟨∑ l : Fin pf.pres.D.numLeaves, d l, ?_⟩
  rw [← pf.pres.hpkt_sum j g u, Nat.cast_sum]
  exact Finset.sum_congr rfl fun l _ => hd l

/-- Every symmetric target order `symTargetProfile` of `pf` is a natural number. -/
lemma symTargetProfile_isNat (pf : PresentedFrame spec)
    (k_idx : Fin (2 * pf.m + 1)) (g : pf.F_data.G) (u : ℝ) :
    ∃ d : ℕ, symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx g u = (d : ℝ) := by
  unfold symTargetProfile slotProfileOfPieces
  by_cases hi : ∃ i : Fin pf.q.N, u ∈ Set.Ico (pf.q.core.ℓ i) (pf.q.core.r i)
  · obtain ⟨i₀, hi₀⟩ := hi
    refine ⟨pf.m * (2 * pf.q.trace i₀ - pf.q.orders i₀) + k_idx.val * pf.q.orders i₀, ?_⟩
    rw [Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem hi₀]
      have hdom : pf.q.orders i₀ ≤ 2 * pf.q.trace i₀ := pf.q.dom i₀
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hdom]
      push_cast; ring
    · intro i _ hne
      have hnot : u ∉ Set.Ico (pf.q.core.ℓ i) (pf.q.core.r i) := fun hmem => by
        rcases pf.q.core.hdisj i i₀ hne with h12 | h21
        · linarith [hmem.2, hi₀.1]
        · linarith [hi₀.2, hmem.1]
      rw [Set.indicator_of_notMem hnot]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · refine ⟨0, ?_⟩
    rw [Nat.cast_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : u ∉ Set.Ico (pf.q.core.ℓ i) (pf.q.core.r i) := fun hmem => hi ⟨i, hmem⟩
    rw [Set.indicator_of_notMem hnot]

/-- Every scalar auxiliary order `pf.pres.q_sc h g u` is a natural number. -/
theorem q_sc_isNat (pf : PresentedFrame spec)
    (h : pf.pres.ιH) (g : pf.F_data.G) (u : ℝ) :
    ∃ m : ℕ, pf.pres.q_sc h g u = (m : ℝ) := by
  let φ : ℝ → ℝ := fun x => if ∃ m : ℕ, x = (m : ℝ) then 0 else 1
  have hφ0 : φ 0 = 0 := ite_eq_left ⟨0, by simp⟩
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => by
    dsimp only [φ]; split_ifs <;> norm_num
  have hsum := pf.pres.hsum_test_zero g u φ hφ0
  have hLHS : ∑ j : pf.pres.ιP, φ (pf.pres.q_pkt j g u) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    dsimp only [φ]
    rw [ite_eq_left (q_pkt_isNat pf j g u)]
  have hsym : ∑ k_idx : Fin (2 * pf.m + 1),
      φ (symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx g u) = 0 := by
    refine Finset.sum_eq_zero fun k_idx _ => ?_
    dsimp only [φ]
    rw [ite_eq_left (symTargetProfile_isNat pf k_idx g u)]
  rw [hLHS, hsym, zero_add] at hsum
  have hsc0 : φ (pf.pres.q_sc h g u) = 0 := by
    have hle : φ (pf.pres.q_sc h g u) ≤ ∑ h' : pf.pres.ιH, φ (pf.pres.q_sc h' g u) :=
      Finset.single_le_sum (f := fun h' => φ (pf.pres.q_sc h' g u))
        (fun h' _ => hφ_nn _) (Finset.mem_univ h)
    linarith [hφ_nn (pf.pres.q_sc h g u)]
  by_contra hnot
  dsimp only [φ] at hsc0
  rw [ite_eq_right hnot] at hsc0
  exact one_ne_zero hsc0

/-! ### 1.2 Common `SlotPartition` for `PresentedFrame` and Exact Profile Sum Formulas -/

/-- Exact indicator-sum formula for `R_slot` on a disjoint `SlotPartition`. -/
lemma R_slot_eq_sum_width {F : CyclotomicFieldData} {ι : Type} [Fintype ι] {M : ℕ}
    (part : SlotPartition ι)
    (eG : Gal(EM spec.base M / ℚ) ≃* F.G)
    (b : F.G → ℝ → ℝ) (val : ι → Gal(EM spec.base M / ℚ) → ℝ)
    (hdisj : ∀ i₁ i₂ : ι, i₁ ≠ i₂ →
      (part.piece i₁).hi ≤ (part.piece i₂).lo ∨ (part.piece i₂).hi ≤ (part.piece i₁).lo)
    (hval : ∀ i g, ∀ u ∈ (part.piece i : Set ℝ), b (eG g) u = val i g)
    (hout : ∀ g u, (∀ i, u ∉ (part.piece i : Set ℝ)) → b (eG g) u = 0) :
    R_slot F b = ∑ i : ι, (part.piece i).width * ∑ g : Gal(EM spec.base M / ℚ), val i g := by
  have hpiece : ∀ g : Gal(EM spec.base M / ℚ), ∀ u : ℝ,
      b (eG g) u = ∑ i : ι, Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u := by
    intro g u
    by_cases hex : ∃ i : ι, u ∈ (part.piece i : Set ℝ)
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [hval i₀ g u hi₀, Finset.sum_eq_single i₀]
      · rw [Set.indicator_of_mem hi₀]
      · intro i _ hne
        have hnot : u ∉ (part.piece i : Set ℝ) := fun hi => by
          rcases hdisj i i₀ hne with h12 | h21
          · linarith [hi.2, hi₀.1]
          · linarith [hi₀.2, hi.1]
        rw [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · push Not at hex
      rw [hout g u hex]
      symm
      refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hex i) _
  have hR_ind : ∀ (B : Band) (c : ℝ),
      (R_int (fun u => ((Set.indicator (B : Set ℝ) (fun _ => c) u : ℝ) : ℂ))).re =
        B.width * c := by
    intro B c
    have hfun : (fun u => ((Set.indicator (B : Set ℝ) (fun _ => c) u : ℝ) : ℂ)) =
        Set.indicator (Set.Ico B.lo B.hi) (fun _ => (c : ℂ)) := by
      ext u; by_cases hu : u ∈ (B : Set ℝ)
      · have hu' : u ∈ Set.Ico B.lo B.hi := hu
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
      · have hu' : u ∉ Set.Ico B.lo B.hi := hu
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu', Complex.ofReal_zero]
    rw [hfun, ← H_mellin_one, H_mellin_indicator_Ico B.pos B.lt (c : ℂ) 1,
      ite_eq_right (one_ne_zero), div_one]
    have hcast : (c : ℂ) * ((B.lo : ℂ) ^ (-(1 : ℂ)) - (B.hi : ℂ) ^ (-(1 : ℂ))) =
        ((B.width * c : ℝ) : ℂ) := by
      rw [Complex.cpow_neg_one, Complex.cpow_neg_one]
      unfold Band.width; push_cast; ring
    rw [hcast, Complex.ofReal_re]
  have hR_g : ∀ g : Gal(EM spec.base M / ℚ),
      (R_int (fun u => (b (eG g) u : ℂ))).re = ∑ i : ι, (part.piece i).width * val i g := by
    intro g
    have hstep : ∀ i : ι,
        IsStepProfile (fun u => ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) := by
      intro i
      have hfun : (fun u => ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) =
          Set.indicator (Set.Ico (part.piece i).lo (part.piece i).hi) (fun _ => (val i g : ℂ)) := by
        ext u; by_cases hu : u ∈ (part.piece i : Set ℝ)
        · have hu' : u ∈ Set.Ico (part.piece i).lo (part.piece i).hi := hu
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
        · have hu' : u ∉ Set.Ico (part.piece i).lo (part.piece i).hi := hu
          rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu', Complex.ofReal_zero]
      rw [hfun]
      exact IsStepProfile.indicator_Ico (part.piece i).pos (part.piece i).lt _
    have hbg : (fun u => (b (eG g) u : ℂ)) =
        fun u => ∑ i : ι, ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ) := by
      ext u; rw [hpiece g u, Complex.ofReal_sum]
    have hsum_R : ∀ (S : Finset ι),
        R_int (fun u => ∑ i ∈ S, ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) =
          ∑ i ∈ S, R_int (fun u => ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [R_int]
      | @insert a S ha ih =>
        have hfn : (fun u => ∑ i ∈ insert a S,
              ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) =
            fun u => ((Set.indicator (part.piece a : Set ℝ) (fun _ => val a g) u : ℝ) : ℂ) +
              ∑ i ∈ S, ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ) := by
          ext u; exact Finset.sum_insert ha
        have hS_step : IsStepProfile (fun u => ∑ i ∈ S,
            ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) :=
          IsStepProfile.finset_sum S fun i _ => hstep i
        rw [hfn, ← H_mellin_one, H_mellin_add (hstep a) hS_step 1, H_mellin_one, H_mellin_one,
          ih, Finset.sum_insert ha]
    rw [hbg, hsum_R Finset.univ, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => hR_ind (part.piece i) (val i g)
  unfold R_slot
  rw [← Equiv.sum_comp eG.toEquiv]
  have hrew : ∀ g : Gal(EM spec.base M / ℚ), (R_int (fun u => (b (eG.toEquiv g) u : ℂ))).re =
      ∑ i : ι, (part.piece i).width * val i g := fun g => hR_g g
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

/-- Exact indicator-sum formula for `B_slot` on a disjoint `SlotPartition`. -/
lemma B_slot_eq_sum_len {F : CyclotomicFieldData} {ι : Type} [Fintype ι] {M : ℕ}
    (part : SlotPartition ι)
    (eG : Gal(EM spec.base M / ℚ) ≃* F.G)
    (b : F.G → ℝ → ℝ) (val : ι → Gal(EM spec.base M / ℚ) → ℝ)
    (hdisj : ∀ i₁ i₂ : ι, i₁ ≠ i₂ →
      (part.piece i₁).hi ≤ (part.piece i₂).lo ∨ (part.piece i₂).hi ≤ (part.piece i₁).lo)
    (hval : ∀ i g, ∀ u ∈ (part.piece i : Set ℝ), b (eG g) u = val i g)
    (hout : ∀ g u, (∀ i, u ∉ (part.piece i : Set ℝ)) → b (eG g) u = 0) :
    B_slot F b = ∑ i : ι, (part.piece i).len * ∑ g : Gal(EM spec.base M / ℚ), val i g := by
  have hpiece : ∀ g : Gal(EM spec.base M / ℚ), ∀ u : ℝ,
      b (eG g) u = ∑ i : ι, Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u := by
    intro g u
    by_cases hex : ∃ i : ι, u ∈ (part.piece i : Set ℝ)
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [hval i₀ g u hi₀, Finset.sum_eq_single i₀]
      · rw [Set.indicator_of_mem hi₀]
      · intro i _ hne
        have hnot : u ∉ (part.piece i : Set ℝ) := fun hi => by
          rcases hdisj i i₀ hne with h12 | h21
          · linarith [hi.2, hi₀.1]
          · linarith [hi₀.2, hi.1]
        rw [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · push Not at hex
      rw [hout g u hex]
      symm
      refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hex i) _
  have hB_ind : ∀ (B : Band) (c : ℝ),
      (B_int (fun u => ((Set.indicator (B : Set ℝ) (fun _ => c) u : ℝ) : ℂ))).re =
        B.len * c := by
    intro B c
    have hfun : (fun u => ((Set.indicator (B : Set ℝ) (fun _ => c) u : ℝ) : ℂ)) =
        Set.indicator (Set.Ico B.lo B.hi) (fun _ => (c : ℂ)) := by
      ext u; by_cases hu : u ∈ (B : Set ℝ)
      · have hu' : u ∈ Set.Ico B.lo B.hi := hu
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
      · have hu' : u ∉ Set.Ico B.lo B.hi := hu
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu', Complex.ofReal_zero]
    rw [hfun, ← H_mellin_zero, H_mellin_indicator_Ico B.pos B.lt (c : ℂ) 0, ite_eq_left rfl]
    have hcast : (c : ℂ) * ((Real.log (B.hi / B.lo) : ℝ) : ℂ) = ((B.len * c : ℝ) : ℂ) := by
      unfold Band.len; push_cast; ring
    rw [hcast, Complex.ofReal_re]
  have hB_g : ∀ g : Gal(EM spec.base M / ℚ),
      (B_int (fun u => (b (eG g) u : ℂ))).re = ∑ i : ι, (part.piece i).len * val i g := by
    intro g
    have hstep : ∀ i : ι,
        IsStepProfile (fun u => ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) := by
      intro i
      have hfun : (fun u => ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) =
          Set.indicator (Set.Ico (part.piece i).lo (part.piece i).hi) (fun _ => (val i g : ℂ)) := by
        ext u; by_cases hu : u ∈ (part.piece i : Set ℝ)
        · have hu' : u ∈ Set.Ico (part.piece i).lo (part.piece i).hi := hu
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
        · have hu' : u ∉ Set.Ico (part.piece i).lo (part.piece i).hi := hu
          rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu', Complex.ofReal_zero]
      rw [hfun]
      exact IsStepProfile.indicator_Ico (part.piece i).pos (part.piece i).lt _
    have hbg : (fun u => (b (eG g) u : ℂ)) =
        fun u => ∑ i : ι, ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ) := by
      ext u; rw [hpiece g u, Complex.ofReal_sum]
    have hsum_B : ∀ (S : Finset ι),
        B_int (fun u => ∑ i ∈ S, ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) =
          ∑ i ∈ S, B_int (fun u => ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [B_int]
      | @insert a S ha ih =>
        have hfn : (fun u => ∑ i ∈ insert a S,
              ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) =
            fun u => ((Set.indicator (part.piece a : Set ℝ) (fun _ => val a g) u : ℝ) : ℂ) +
              ∑ i ∈ S, ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ) := by
          ext u; exact Finset.sum_insert ha
        have hS_step : IsStepProfile (fun u => ∑ i ∈ S,
            ((Set.indicator (part.piece i : Set ℝ) (fun _ => val i g) u : ℝ) : ℂ)) :=
          IsStepProfile.finset_sum S fun i _ => hstep i
        rw [hfn, ← H_mellin_zero, H_mellin_add (hstep a) hS_step 0, H_mellin_zero, H_mellin_zero,
          ih, Finset.sum_insert ha]
    rw [hbg, hsum_B Finset.univ, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => hB_ind (part.piece i) (val i g)
  unfold B_slot
  rw [← Equiv.sum_comp eG.toEquiv]
  have hrew : ∀ g : Gal(EM spec.base M / ℚ), (B_int (fun u => (b (eG.toEquiv g) u : ℂ))).re =
      ∑ i : ι, (part.piece i).len * val i g := fun g => hB_g g
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

/-- Exact indicator-sum formula for `R2_slot` on a disjoint `SlotPartition`. -/
lemma R2_slot_eq_sum_width {F : CyclotomicFieldData} {ι : Type} [Fintype ι] {M : ℕ}
    (part : SlotPartition ι)
    (eG : Gal(EM spec.base M / ℚ) ≃* F.G)
    (b : F.G → ℝ → ℝ) (val : ι → Gal(EM spec.base M / ℚ) → ℝ)
    (hdisj : ∀ i₁ i₂ : ι, i₁ ≠ i₂ →
      (part.piece i₁).hi ≤ (part.piece i₂).lo ∨ (part.piece i₂).hi ≤ (part.piece i₁).lo)
    (hval : ∀ i g, ∀ u ∈ (part.piece i : Set ℝ), b (eG g) u = val i g)
    (hout : ∀ g u, (∀ i, u ∉ (part.piece i : Set ℝ)) → b (eG g) u = 0) :
    R2_slot F b = ∑ i : ι, (part.piece i).width * ∑ g : Gal(EM spec.base M / ℚ), (val i g) ^ 2 := by
  have hsq : R2_slot F b = R_slot F (fun g u => (b g u) ^ 2) := rfl
  rw [hsq]
  exact R_slot_eq_sum_width part eG (fun g u => (b g u) ^ 2) (fun i g => (val i g) ^ 2) hdisj
    (fun i g u hu => by rw [hval i g u hu])
    (fun g u hu => by rw [hout g u hu, zero_pow two_ne_zero])

/-- Common finite disjoint `SlotPartition` and exact natural-number order tables for a
`PresentedFrame spec`, refining all packet, leaf, scalar, trace, mark, core, and two-band
intervals simultaneously. -/
structure FrameSlotPartition (pf : PresentedFrame spec) where
  N_part : ℕ
  hN_pos : 0 < N_part
  part : SlotPartition (Fin N_part)
  hdisj : ∀ i₁ i₂ : Fin N_part, i₁ ≠ i₂ →
    (part.piece i₁).hi ≤ (part.piece i₂).lo ∨ (part.piece i₂).hi ≤ (part.piece i₁).lo
  u_min : ℝ
  u_max : ℝ
  hu_min : 0 < u_min
  hu_lt : u_min < u_max
  hbounds : ∀ i : Fin N_part, u_min ≤ (part.piece i).lo ∧ (part.piece i).hi ≤ u_max
  coreOf : Fin N_part → Option (Fin pf.q.N)
  hcore_some : ∀ i c₀, coreOf i = some c₀ →
    pf.q.core.ℓ c₀ ≤ (part.piece i).lo ∧ (part.piece i).hi ≤ pf.q.core.r c₀
  hcore_none : ∀ i, coreOf i = none →
    ∀ c₀ : Fin pf.q.N, (part.piece i).hi ≤ pf.q.core.ℓ c₀ ∨ pf.q.core.r c₀ ≤ (part.piece i).lo
  hcore_cover : ∀ c₀ : Fin pf.q.N, ∀ u ∈ Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀),
    ∃ i : Fin N_part, u ∈ (part.piece i : Set ℝ) ∧ coreOf i = some c₀
  hmark_I1 : ∀ i : Fin N_part,
    (spec.bands.a₁ ≤ (part.piece i).lo ∧ (part.piece i).hi ≤ spec.bands.a₂) ∨
      (part.piece i).hi ≤ spec.bands.a₁ ∨ spec.bands.a₂ ≤ (part.piece i).lo
  hmark_I2 : ∀ i : Fin N_part,
    (spec.bands.a₂ ≤ (part.piece i).lo ∧ (part.piece i).hi ≤ spec.bands.b₂) ∨
      (part.piece i).hi ≤ spec.bands.a₂ ∨ spec.bands.b₂ ≤ (part.piece i).lo
  hmark_I3 : ∀ i : Fin N_part,
    (spec.bands.b₂ ≤ (part.piece i).lo ∧ (part.piece i).hi ≤ spec.bands.b₁) ∨
      (part.piece i).hi ≤ spec.bands.b₂ ∨ spec.bands.b₁ ≤ (part.piece i).lo
  hmark_cover1 : ∀ u ∈ Set.Ico spec.bands.a₁ spec.bands.a₂, ∃ i : Fin N_part, u ∈ (part.piece i : Set ℝ)
  hmark_cover2 : ∀ u ∈ Set.Ico spec.bands.a₂ spec.bands.b₂, ∃ i : Fin N_part, u ∈ (part.piece i : Set ℝ)
  hmark_cover3 : ∀ u ∈ Set.Ico spec.bands.b₂ spec.bands.b₁, ∃ i : Fin N_part, u ∈ (part.piece i : Set ℝ)
  qPktNat : Fin N_part → Gal(EM spec.base pf.M / ℚ) → pf.pres.ιP → ℕ
  dLeafNat : Fin N_part → Gal(EM spec.base pf.M / ℚ) → pf.pres.ιP → Fin pf.pres.D.numLeaves → ℕ
  qScNat : Fin N_part → Gal(EM spec.base pf.M / ℚ) → pf.pres.ιH → ℕ
  tNat : Fin N_part → ℕ
  aNat : Fin N_part → ℕ
  qSymNat : Fin N_part → Fin (2 * pf.m + 1) → ℕ
  hdLeaf_le : ∀ i g j l, dLeafNat i g j l ≤ 1
  hqPkt_sum_leaf : ∀ i g j, ∑ l : Fin pf.pres.D.numLeaves, dLeafNat i g j l = qPktNat i g j
  haNat_le_2t : ∀ i, aNat i ≤ 2 * tNat i
  haNat_le_2 : ∀ i, aNat i ≤ 2
  htNat_core : ∀ i, tNat i = (coreOf i).elim 0 pf.q.trace
  haNat_core : ∀ i, aNat i = (coreOf i).elim 0 pf.q.orders
  hqSym_eq : ∀ i k_idx, qSymNat i k_idx = pf.m * (2 * tNat i - aNat i) + k_idx.val * aNat i
  hqPkt_on : ∀ i g j, ∀ u ∈ (part.piece i : Set ℝ),
    pf.pres.q_pkt j (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = (qPktNat i g j : ℝ)
  hqPkt_out : ∀ g j u, (∀ i, u ∉ (part.piece i : Set ℝ)) →
    pf.pres.q_pkt j (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = 0
  hdLeaf_on : ∀ i g j l, ∀ u ∈ (part.piece i : Set ℝ),
    pf.pres.d_leaf j l (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = (dLeafNat i g j l : ℝ)
  hdLeaf_out : ∀ g j l u, (∀ i, u ∉ (part.piece i : Set ℝ)) →
    pf.pres.d_leaf j l (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = 0
  hqSc_on : ∀ i g h, ∀ u ∈ (part.piece i : Set ℝ),
    pf.pres.q_sc h (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = (qScNat i g h : ℝ)
  hqSc_out : ∀ g h u, (∀ i, u ∉ (part.piece i : Set ℝ)) →
    pf.pres.q_sc h (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = 0
  ht_on : ∀ i, ∀ u ∈ (part.piece i : Set ℝ), pf.q.t u = tNat i
  ht_out : ∀ u, (∀ i, u ∉ (part.piece i : Set ℝ)) → pf.q.t u = 0
  ha_on : ∀ i, ∀ u ∈ (part.piece i : Set ℝ), spec.bands.aProfile u = (aNat i : ℝ)
  ha_out : ∀ u, (∀ i, u ∉ (part.piece i : Set ℝ)) → spec.bands.aProfile u = 0
  hqSym_on : ∀ i g k_idx, ∀ u ∈ (part.piece i : Set ℝ),
    symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx
      (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = (qSymNat i k_idx : ℝ)
  hqSym_out : ∀ g k_idx u, (∀ i, u ∉ (part.piece i : Set ℝ)) →
    symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx
      (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = 0

/-- Existence of a common `FrameSlotPartition` for every `PresentedFrame spec`. -/
theorem exists_frameSlotPartition (pf : PresentedFrame spec) :
    Nonempty (FrameSlotPartition pf) := by
  let F := pf.F_data
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  -- Index type for all step profiles to refine simultaneously:
  -- packets + leaves + scalars + core pieces + 3 mark intervals + `[a₁, a₁ + 1)` anchor.
  let FamIdx : Type :=
    pf.pres.ιP ⊕ (pf.pres.ιP × Fin pf.pres.D.numLeaves) ⊕ pf.pres.ιH ⊕ Fin pf.q.N ⊕ Fin 4
  have : Fintype FamIdx := inferInstance
  let fam : FamIdx → F.G → ℝ → ℝ
    | Sum.inl j => pf.pres.q_pkt j
    | Sum.inr (Sum.inl jl) => pf.pres.d_leaf jl.1 jl.2
    | Sum.inr (Sum.inr (Sum.inl h)) => pf.pres.q_sc h
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl c₀))) =>
        fun _ u => Set.indicator (Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀)) (fun _ => (1 : ℝ)) u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr m))) =>
        match m.val with
        | 0 => fun _ u => Set.indicator (Set.Ico spec.bands.a₁ spec.bands.a₂) (fun _ => (1 : ℝ)) u
        | 1 => fun _ u => Set.indicator (Set.Ico spec.bands.a₂ spec.bands.b₂) (fun _ => (1 : ℝ)) u
        | 2 => fun _ u => Set.indicator (Set.Ico spec.bands.b₂ spec.bands.b₁) (fun _ => (1 : ℝ)) u
        | _ => fun _ u => Set.indicator (Set.Ico spec.bands.a₁ (spec.bands.a₁ + 1)) (fun _ => (1 : ℝ)) u
  have hisRealStep_Ico : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IsRealStepProfile (Set.indicator (Set.Ico a b) (fun _ => (1 : ℝ))) := fun {a b} ha hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨[], by simp, fun u => by simp⟩
    · refine ⟨[(a, b, 1)], ?_, fun u => by simp⟩
      intro p hp; rw [List.mem_singleton] at hp; subst hp; exact ⟨ha, hlt⟩
  have hfam_step : ∀ x : FamIdx, IsRealSlotStepProfile (fam x) := by
    intro x
    rcases x with j | jl | h | c₀ | m
    · exact pf.pres.hpkt_step j
    · exact (pf.pres.hleaf_spec jl.1 jl.2).1
    · exact pf.pres.hq_sc_step h
    · intro g
      refine ⟨[(pf.q.core.ℓ c₀, pf.q.core.r c₀, 1)], ?_, fun u => by simp [fam]⟩
      intro p hp; rw [List.mem_singleton] at hp; subst hp
      exact ⟨pf.q.core.ℓ_pos c₀, (pf.q.core.hcore c₀).2.1⟩
    · intro g
      fin_cases m
      · exact hisRealStep_Ico spec.bands.ha₁ spec.bands.h12
      · exact hisRealStep_Ico spec.bands.ha₂ spec.bands.h22
      · exact hisRealStep_Ico spec.bands.hb₂ spec.bands.h21
      · exact hisRealStep_Ico spec.bands.ha₁ (by linarith)
  let eIdx : Fin (Fintype.card FamIdx) ≃ FamIdx := (Fintype.equivFin FamIdx).symm
  obtain ⟨L, ℓ', r', hpos, hlt, hdisj, q, hrep, hcore_dich, hq_at⟩ :=
    exists_common_slot_partition F pf.q.core (fun idx => fam (eIdx idx)) (fun idx => hfam_step (eIdx idx))
  -- Helper: evaluate `fam x g u` inside and outside the partition.
  have hfam_eq : ∀ (x : FamIdx) (g : F.G) (u : ℝ),
      fam x g u = ∑ i : Fin L, Set.indicator (Set.Ico (ℓ' i) (r' i)) (fun _ => fam x g (ℓ' i)) u := by
    intro x g u
    have h1 := hrep (eIdx.symm x) g u
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    unfold slotProfileOfPieces
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := hq_at (eIdx.symm x) g i
    rw [Equiv.apply_symm_apply] at h2
    rw [h2]
  -- Build `SlotPartition (Fin L)`
  let piece : Fin L → Band := fun i => ⟨ℓ' i, r' i, hpos i, hlt i⟩
  have hpiece_mem : ∀ (i : Fin L) (u : ℝ), u ∈ (piece i : Set ℝ) ↔ u ∈ Set.Ico (ℓ' i) (r' i) := by
    intro i u; rfl
  let hpart : SlotPartition (Fin L) :=
    { piece := piece
      disjoint_Ioo := fun i₁ i₂ hne => by
        rw [Set.disjoint_left]
        intro u hu₁ hu₂
        rcases hdisj i₁ i₂ hne with h12 | h21
        · linarith [hu₁.2, hu₂.1]
        · linarith [hu₂.2, hu₁.1] }
  have hfam_on : ∀ (x : FamIdx) (i : Fin L) (g : F.G) (u : ℝ),
      u ∈ (hpart.piece i : Set ℝ) → fam x g u = fam x g (ℓ' i) := by
    intro x i g u hu
    rw [hfam_eq x g u, Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem ((hpiece_mem i u).mp hu)]
    · intro i' _ hne
      have hnot : u ∉ Set.Ico (ℓ' i') (r' i') := fun hi' => by
        have hu' := (hpiece_mem i u).mp hu
        rcases hdisj i' i hne with h12 | h21
        · linarith [hi'.2, hu'.1]
        · linarith [hu'.2, hi'.1]
      rw [Set.indicator_of_notMem hnot]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hfam_out : ∀ (x : FamIdx) (g : F.G) (u : ℝ),
      (∀ i : Fin L, u ∉ (hpart.piece i : Set ℝ)) → fam x g u = 0 := by
    intro x g u hout
    rw [hfam_eq x g u]
    refine Finset.sum_eq_zero fun i _ =>
      Set.indicator_of_notMem (fun hi => hout i ((hpiece_mem i u).mpr hi)) _
  -- Helper for indicator of an interval `[a, b)` (`a < b`) included in `fam`:
  have hind_split : ∀ (x : FamIdx) (a b : ℝ), a < b →
      (∀ g u, fam x g u = Set.indicator (Set.Ico a b) (fun _ => (1 : ℝ)) u) →
      (∀ i : Fin L, (a ≤ ℓ' i ∧ r' i ≤ b) ∨ r' i ≤ a ∨ b ≤ ℓ' i) ∧
      (∀ u ∈ Set.Ico a b, ∃ i : Fin L, u ∈ (hpart.piece i : Set ℝ)) := by
    intro x a b hab hfx
    have hcov : ∀ u ∈ Set.Ico a b, ∃ i : Fin L, u ∈ (hpart.piece i : Set ℝ) := by
      intro u hu
      by_contra hnot; push Not at hnot
      have h0 := hfam_out x 1 u hnot
      rw [hfx 1 u, Set.indicator_of_mem hu] at h0
      exact one_ne_zero h0
    refine ⟨fun i => ?_, hcov⟩
    by_cases hmem : ℓ' i ∈ Set.Ico a b
    · left
      refine ⟨hmem.1, ?_⟩
      by_contra hgt; push Not at hgt
      have hmid_in : b ∈ Set.Ico (ℓ' i) (r' i) := ⟨hmem.2.le, hgt⟩
      have h1 := hfam_on x i 1 b ((hpiece_mem i b).mpr hmid_in)
      rw [hfx 1 b, hfx 1 (ℓ' i), Set.indicator_of_mem hmem,
        Set.indicator_of_notMem (fun h => lt_irrefl b h.2)] at h1
      exact zero_ne_one h1
    · right
      rcases lt_or_ge (ℓ' i) a with hlt_a | hge_a
      · left
        by_contra hgt; push Not at hgt
        have ha_in : a ∈ Set.Ico (ℓ' i) (r' i) := ⟨hlt_a.le, hgt⟩
        have h1 := hfam_on x i 1 a ((hpiece_mem i a).mpr ha_in)
        have ha_ab : a ∈ Set.Ico a b := ⟨le_rfl, hab⟩
        rw [hfx 1 a, hfx 1 (ℓ' i), Set.indicator_of_notMem hmem,
          Set.indicator_of_mem ha_ab] at h1
        exact one_ne_zero h1
      · right
        by_contra hlt_b; push Not at hlt_b
        exact hmem ⟨hge_a, hlt_b⟩
  -- Apply `hind_split` to the anchor `[a₁, a₁ + 1)` and the 3 mark intervals (handling degenerate endpoints).
  have hI0 := hind_split (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨3, by omega⟩))))
    spec.bands.a₁ (spec.bands.a₁ + 1) (by linarith) (fun _ _ => rfl)
  have hI1 : (∀ i : Fin L, (spec.bands.a₁ ≤ ℓ' i ∧ r' i ≤ spec.bands.a₂) ∨
        r' i ≤ spec.bands.a₁ ∨ spec.bands.a₂ ≤ ℓ' i) ∧
      (∀ u ∈ Set.Ico spec.bands.a₁ spec.bands.a₂, ∃ i : Fin L, u ∈ (hpart.piece i : Set ℝ)) := by
    rcases eq_or_lt_of_le spec.bands.h12 with heq | hlt1
    · refine ⟨fun i => ?_, fun u hu => by rw [heq] at hu; exact absurd hu.1 (not_le.mpr hu.2)⟩
      rcases hI0.1 i with ⟨h1, _⟩ | h2 | h3
      · exact Or.inr (Or.inr (heq ▸ h1))
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by linarith))
    · exact hind_split (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨0, by omega⟩))))
        spec.bands.a₁ spec.bands.a₂ hlt1 (fun _ _ => rfl)
  have hI2 : (∀ i : Fin L, (spec.bands.a₂ ≤ ℓ' i ∧ r' i ≤ spec.bands.b₂) ∨
        r' i ≤ spec.bands.a₂ ∨ spec.bands.b₂ ≤ ℓ' i) ∧
      (∀ u ∈ Set.Ico spec.bands.a₂ spec.bands.b₂, ∃ i : Fin L, u ∈ (hpart.piece i : Set ℝ)) := by
    rcases eq_or_lt_of_le spec.bands.h22 with heq | hlt2
    · refine ⟨fun i => ?_, fun u hu => by rw [heq] at hu; exact absurd hu.1 (not_le.mpr hu.2)⟩
      rcases hI1.1 i with ⟨_, h1⟩ | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inl (h2.trans spec.bands.h12))
      · exact Or.inr (Or.inr (heq ▸ h3))
    · exact hind_split (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨1, by omega⟩))))
        spec.bands.a₂ spec.bands.b₂ hlt2 (fun _ _ => rfl)
  have hI3 : (∀ i : Fin L, (spec.bands.b₂ ≤ ℓ' i ∧ r' i ≤ spec.bands.b₁) ∨
        r' i ≤ spec.bands.b₂ ∨ spec.bands.b₁ ≤ ℓ' i) ∧
      (∀ u ∈ Set.Ico spec.bands.b₂ spec.bands.b₁, ∃ i : Fin L, u ∈ (hpart.piece i : Set ℝ)) := by
    rcases eq_or_lt_of_le spec.bands.h21 with heq | hlt3
    · refine ⟨fun i => ?_, fun u hu => by rw [heq] at hu; exact absurd hu.1 (not_le.mpr hu.2)⟩
      rcases hI2.1 i with ⟨_, h1⟩ | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inl (h2.trans spec.bands.h22))
      · exact Or.inr (Or.inr (heq ▸ h3))
    · exact hind_split (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨2, by omega⟩))))
        spec.bands.b₂ spec.bands.b₁ hlt3 (fun _ _ => rfl)
  -- `0 < L` since `spec.bands.a₁ ∈ [a₁, a₁ + 1)` is covered by some piece.
  have hL_pos : 0 < L := by
    obtain ⟨i, _⟩ := hI0.2 spec.bands.a₁ ⟨le_rfl, by linarith⟩
    exact Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ i))
  have : Nonempty (Fin L) := ⟨⟨0, hL_pos⟩⟩
  -- Global bounds `u_min` and `u_max`
  let u_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ℓ'
  let u_max : ℝ := Finset.univ.sup' Finset.univ_nonempty r'
  have hu_min : 0 < u_min := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ℓ'
    dsimp only [u_min]; rw [hi]; exact hpos i
  have hbounds : ∀ i : Fin L, u_min ≤ (hpart.piece i).lo ∧ (hpart.piece i).hi ≤ u_max := fun i =>
    ⟨Finset.inf'_le ℓ' (Finset.mem_univ i), Finset.le_sup' r' (Finset.mem_univ i)⟩
  have hu_lt : u_min < u_max := by
    have i0 : Fin L := ⟨0, hL_pos⟩
    exact lt_of_le_of_lt (hbounds i0).1 (lt_of_lt_of_le (hlt i0) (hbounds i0).2)
  -- Core assignment `coreOf : Fin L → Option (Fin pf.q.N)`
  let coreOf : Fin L → Option (Fin pf.q.N) := fun i =>
    if h : ∃ c₀ : Fin pf.q.N, pf.q.core.ℓ c₀ ≤ ℓ' i ∧ r' i ≤ pf.q.core.r c₀ then
      some h.choose
    else none
  have hcore_some : ∀ i c₀, coreOf i = some c₀ →
      pf.q.core.ℓ c₀ ≤ (hpart.piece i).lo ∧ (hpart.piece i).hi ≤ pf.q.core.r c₀ := by
    intro i c₀ hEq
    dsimp only [coreOf] at hEq
    split_ifs at hEq with h
    · cases hEq; exact h.choose_spec
  have hcore_none : ∀ i, coreOf i = none →
      ∀ c₀ : Fin pf.q.N, (hpart.piece i).hi ≤ pf.q.core.ℓ c₀ ∨ pf.q.core.r c₀ ≤ (hpart.piece i).lo := by
    intro i hEq c₀
    dsimp only [coreOf] at hEq
    by_cases h : ∃ c₁ : Fin pf.q.N, pf.q.core.ℓ c₁ ≤ ℓ' i ∧ r' i ≤ pf.q.core.r c₁
    · rw [dite_eq_left h] at hEq
      exact absurd hEq (Option.some_ne_none _)
    · rcases hcore_dich i with hex | hle | hge | ⟨_, _, hall⟩
      · exact absurd hex h
      · left; exact hle.trans (pf.q.core.hcore c₀).1
      · right; exact (pf.q.core.hcore c₀).2.2.trans hge
      · exact hall c₀
  have hcore_cover : ∀ c₀ : Fin pf.q.N, ∀ u ∈ Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀),
      ∃ i : Fin L, u ∈ (hpart.piece i : Set ℝ) ∧ coreOf i = some c₀ := by
    intro c₀ u hu
    have hc := hind_split (Sum.inr (Sum.inr (Sum.inr (Sum.inl c₀)))) (pf.q.core.ℓ c₀) (pf.q.core.r c₀)
      (pf.q.core.hcore c₀).2.1 (fun _ _ => rfl)
    obtain ⟨i, hi⟩ := hc.2 u hu
    refine ⟨i, hi, ?_⟩
    have hui := (hpiece_mem i u).mp hi
    rcases hc.1 i with hin | hle | hge
    · dsimp only [coreOf]
      rw [dite_eq_left ⟨c₀, hin⟩]
      congr 1
      have hspec := (⟨c₀, hin⟩ : ∃ c₁ : Fin pf.q.N, pf.q.core.ℓ c₁ ≤ ℓ' i ∧ r' i ≤ pf.q.core.r c₁).choose_spec
      by_contra hne
      rcases pf.q.core.hdisj _ c₀ hne with h12 | h21
      · linarith [hspec.2, hin.1, hlt i]
      · linarith [hin.2, hspec.1, hlt i]
    · linarith [hui.2, hu.1]
    · linarith [hu.2, hui.1]
  -- Extract natural-number tables via `d_leaf_isNat` and `q_sc_isNat`
  have hex_leaf : ∀ (i : Fin L) (g : Gal(EM spec.base pf.M / ℚ)) (j : pf.pres.ιP)
      (l : Fin pf.pres.D.numLeaves),
      ∃ d : ℕ, d ≤ 1 ∧ pf.pres.d_leaf j l (eG g) (ℓ' i) = (d : ℝ) :=
    fun i g j l => d_leaf_isNat pf j l (eG g) (ℓ' i)
  choose dLeafNat hdLeaf_le hdLeaf_eq using hex_leaf
  have hex_sc : ∀ (i : Fin L) (g : Gal(EM spec.base pf.M / ℚ)) (h : pf.pres.ιH),
      ∃ m : ℕ, pf.pres.q_sc h (eG g) (ℓ' i) = (m : ℝ) :=
    fun i g h => q_sc_isNat pf h (eG g) (ℓ' i)
  choose qScNat hqSc_eq using hex_sc
  let qPktNat : Fin L → Gal(EM spec.base pf.M / ℚ) → pf.pres.ιP → ℕ :=
    fun i g j => ∑ l : Fin pf.pres.D.numLeaves, dLeafNat i g j l
  have hqPkt_at : ∀ i g j, pf.pres.q_pkt j (eG g) (ℓ' i) = (qPktNat i g j : ℝ) := by
    intro i g j
    rw [← pf.pres.hpkt_sum j (eG g) (ℓ' i), Nat.cast_sum]
    exact Finset.sum_congr rfl fun l _ => hdLeaf_eq i g j l
  let tNat : Fin L → ℕ := fun i => (coreOf i).elim 0 pf.q.trace
  let aNat : Fin L → ℕ := fun i => (coreOf i).elim 0 pf.q.orders
  let qSymNat : Fin L → Fin (2 * pf.m + 1) → ℕ :=
    fun i k_idx => pf.m * (2 * tNat i - aNat i) + k_idx.val * aNat i
  have haNat_le_2t : ∀ i : Fin L, aNat i ≤ 2 * tNat i := by
    intro i; dsimp only [aNat, tNat]
    cases hc : coreOf i with
    | none => simp
    | some c₀ => simpa using pf.q.dom c₀
  have ht_on : ∀ i : Fin L, ∀ u ∈ (hpart.piece i : Set ℝ), pf.q.t u = tNat i := by
    intro i u hu
    have hui := (hpiece_mem i u).mp hu
    have hteq : (pf.q.t u : ℝ) = SymPresentationResult.traceStep pf.q.core pf.q.trace u :=
      (congrFun pf.q.trace_eq u).symm
    suffices hR : (pf.q.t u : ℝ) = (tNat i : ℝ) by exact_mod_cast hR
    rw [hteq]
    unfold SymPresentationResult.traceStep
    dsimp only [tNat]
    cases hc : coreOf i with
    | none =>
      rw [Option.elim_none, Nat.cast_zero]
      refine Finset.sum_eq_zero fun c₀ _ => ?_
      have hnot : u ∉ Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀) := fun hmem => by
        rcases hcore_none i hc c₀ with h12 | h21
        · linarith [hui.2, h12, hmem.1]
        · linarith [hmem.2, h21, hui.1]
      rw [Set.indicator_of_notMem hnot]
    | some c₀ =>
      rw [Option.elim_some]
      have hsub := hcore_some i c₀ hc
      have hmem : u ∈ Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀) :=
        ⟨hsub.1.trans hui.1, hui.2.trans_le hsub.2⟩
      rw [Finset.sum_eq_single c₀]
      · rw [Set.indicator_of_mem hmem]
      · intro c₁ _ hne
        have hnot : u ∉ Set.Ico (pf.q.core.ℓ c₁) (pf.q.core.r c₁) := fun hmem₁ => by
          rcases pf.q.core.hdisj c₁ c₀ hne with h12 | h21
          · linarith [hmem₁.2, hmem.1]
          · linarith [hmem.2, hmem₁.1]
        rw [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
  have ht_out : ∀ u, (∀ i : Fin L, u ∉ (hpart.piece i : Set ℝ)) → pf.q.t u = 0 := by
    intro u hout
    have hteq : (pf.q.t u : ℝ) = SymPresentationResult.traceStep pf.q.core pf.q.trace u :=
      (congrFun pf.q.trace_eq u).symm
    suffices hR : (pf.q.t u : ℝ) = 0 by exact_mod_cast hR
    rw [hteq]
    unfold SymPresentationResult.traceStep
    refine Finset.sum_eq_zero fun c₀ _ => ?_
    have hnot : u ∉ Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀) := fun hmem => by
      obtain ⟨i, hi, _⟩ := hcore_cover c₀ u hmem
      exact hout i hi
    rw [Set.indicator_of_notMem hnot]
  have ha_on : ∀ i : Fin L, ∀ u ∈ (hpart.piece i : Set ℝ), spec.bands.aProfile u = (aNat i : ℝ) := by
    intro i u hu
    have hui := (hpiece_mem i u).mp hu
    have haeq : spec.bands.aProfile u = SymPresentationResult.traceStep pf.q.core pf.q.orders u :=
      (congrFun pf.q.mark_eq u).symm
    rw [haeq]
    unfold SymPresentationResult.traceStep
    dsimp only [aNat]
    cases hc : coreOf i with
    | none =>
      rw [Option.elim_none, Nat.cast_zero]
      refine Finset.sum_eq_zero fun c₀ _ => ?_
      have hnot : u ∉ Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀) := fun hmem => by
        rcases hcore_none i hc c₀ with h12 | h21
        · linarith [hui.2, h12, hmem.1]
        · linarith [hmem.2, h21, hui.1]
      rw [Set.indicator_of_notMem hnot]
    | some c₀ =>
      rw [Option.elim_some]
      have hsub := hcore_some i c₀ hc
      have hmem : u ∈ Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀) :=
        ⟨hsub.1.trans hui.1, hui.2.trans_le hsub.2⟩
      rw [Finset.sum_eq_single c₀]
      · rw [Set.indicator_of_mem hmem]
      · intro c₁ _ hne
        have hnot : u ∉ Set.Ico (pf.q.core.ℓ c₁) (pf.q.core.r c₁) := fun hmem₁ => by
          rcases pf.q.core.hdisj c₁ c₀ hne with h12 | h21
          · linarith [hmem₁.2, hmem.1]
          · linarith [hmem.2, hmem₁.1]
        rw [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
  have ha_out : ∀ u, (∀ i : Fin L, u ∉ (hpart.piece i : Set ℝ)) → spec.bands.aProfile u = 0 := by
    intro u hout
    have haeq : spec.bands.aProfile u = SymPresentationResult.traceStep pf.q.core pf.q.orders u :=
      (congrFun pf.q.mark_eq u).symm
    rw [haeq]
    unfold SymPresentationResult.traceStep
    refine Finset.sum_eq_zero fun c₀ _ => ?_
    have hnot : u ∉ Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀) := fun hmem => by
      obtain ⟨i, hi, _⟩ := hcore_cover c₀ u hmem
      exact hout i hi
    rw [Set.indicator_of_notMem hnot]
  have haNat_le_2 : ∀ i : Fin L, aNat i ≤ 2 := by
    intro i
    have hmem : ℓ' i ∈ (hpart.piece i : Set ℝ) := (hpiece_mem i (ℓ' i)).mpr ⟨le_rfl, hlt i⟩
    have hEq := ha_on i (ℓ' i) hmem
    have hle : spec.bands.aProfile (ℓ' i) ≤ 2 := by
      unfold NestedTwoBand.aProfile
      by_cases h1 : ℓ' i ∈ Set.Ico spec.bands.a₁ spec.bands.b₁ <;>
        by_cases h2 : ℓ' i ∈ Set.Ico spec.bands.a₂ spec.bands.b₂
      · simp [h1, h2]; norm_num
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hR : (aNat i : ℝ) ≤ (2 : ℕ) := by rw [← hEq]; simpa using hle
    exact_mod_cast hR
  have hqSym_on : ∀ i g k_idx, ∀ u ∈ (hpart.piece i : Set ℝ),
      symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u =
        (qSymNat i k_idx : ℝ) := by
    intro i g k_idx u hu
    have hui := (hpiece_mem i u).mp hu
    unfold symTargetProfile slotProfileOfPieces
    dsimp only [qSymNat, tNat, aNat]
    cases hc : coreOf i with
    | none =>
      simp only [Option.elim_none, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.cast_zero]
      refine Finset.sum_eq_zero fun c₀ _ => ?_
      have hnot : u ∉ Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀) := fun hmem => by
        rcases hcore_none i hc c₀ with h12 | h21
        · linarith [hui.2, h12, hmem.1]
        · linarith [hmem.2, h21, hui.1]
      rw [Set.indicator_of_notMem hnot]
    | some c₀ =>
      simp only [Option.elim_some]
      have hsub := hcore_some i c₀ hc
      have hmem : u ∈ Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀) :=
        ⟨hsub.1.trans hui.1, hui.2.trans_le hsub.2⟩
      rw [Finset.sum_eq_single c₀]
      · rw [Set.indicator_of_mem hmem]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (pf.q.dom c₀)]
        push_cast; ring
      · intro c₁ _ hne
        have hnot : u ∉ Set.Ico (pf.q.core.ℓ c₁) (pf.q.core.r c₁) := fun hmem₁ => by
          rcases pf.q.core.hdisj c₁ c₀ hne with h12 | h21
          · linarith [hmem₁.2, hmem.1]
          · linarith [hmem.2, hmem₁.1]
        rw [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
  have hqSym_out : ∀ g k_idx u, (∀ i : Fin L, u ∉ (hpart.piece i : Set ℝ)) →
      symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u = 0 := by
    intro g k_idx u hout
    unfold symTargetProfile slotProfileOfPieces
    refine Finset.sum_eq_zero fun c₀ _ => ?_
    have hnot : u ∉ Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀) := fun hmem => by
      obtain ⟨i, hi, _⟩ := hcore_cover c₀ u hmem
      exact hout i hi
    rw [Set.indicator_of_notMem hnot]
  exact ⟨{
    N_part := L
    hN_pos := hL_pos
    part := hpart
    hdisj := hdisj
    u_min := u_min
    u_max := u_max
    hu_min := hu_min
    hu_lt := hu_lt
    hbounds := hbounds
    coreOf := coreOf
    hcore_some := hcore_some
    hcore_none := hcore_none
    hcore_cover := hcore_cover
    hmark_I1 := hI1.1
    hmark_I2 := hI2.1
    hmark_I3 := hI3.1
    hmark_cover1 := hI1.2
    hmark_cover2 := hI2.2
    hmark_cover3 := hI3.2
    qPktNat := qPktNat
    dLeafNat := dLeafNat
    qScNat := qScNat
    tNat := tNat
    aNat := aNat
    qSymNat := qSymNat
    hdLeaf_le := hdLeaf_le
    hqPkt_sum_leaf := fun _ _ _ => rfl
    haNat_le_2t := haNat_le_2t
    haNat_le_2 := haNat_le_2
    htNat_core := fun _ => rfl
    haNat_core := fun _ => rfl
    hqSym_eq := fun _ _ => rfl
    hqPkt_on := fun i g j u hu => (hfam_on (Sum.inl j) i (eG g) u hu).trans (hqPkt_at i g j)
    hqPkt_out := fun g j u hout => hfam_out (Sum.inl j) (eG g) u hout
    hdLeaf_on := fun i g j l u hu =>
      (hfam_on (Sum.inr (Sum.inl (j, l))) i (eG g) u hu).trans (hdLeaf_eq i g j l)
    hdLeaf_out := fun g j l u hout => hfam_out (Sum.inr (Sum.inl (j, l))) (eG g) u hout
    hqSc_on := fun i g h u hu =>
      (hfam_on (Sum.inr (Sum.inr (Sum.inl h))) i (eG g) u hu).trans (hqSc_eq i g h)
    hqSc_out := fun g h u hout => hfam_out (Sum.inr (Sum.inr (Sum.inl h))) (eG g) u hout
    ht_on := ht_on
    ht_out := ht_out
    ha_on := ha_on
    ha_out := ha_out
    hqSym_on := hqSym_on
    hqSym_out := hqSym_out
  }⟩

/-! ### 1.3 Complex Conjugation Compatibility (`galEMEquivF_conjAut`) & Maximal Leaf Band Lists -/

/-- Exact compatibility of `galEMEquivF` with complex conjugation: for every complex embedding
`σ : EM k M →+* ℂ` written as `ι₀.comp τ.toRingHom` (`τ : Gal(EM k M / ℚ)`), `galEMEquivF` sends
`Archimedean.conjAut σ` to `(τ₀⁻¹ * A274721.conjAut k * τ₀, -1) = pf.F_data.conj τ₀`, where
`τ₀ = (galEMEquivF ... τ).1`. -/
theorem galEMEquivF_conjAut (pf : PresentedFrame spec) (τ : Gal(EM spec.base pf.M / ℚ)) :
    let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
    let ι₀ : EM spec.base pf.M →+* ℂ := (EMSubfield spec.base pf.M).val.toRingHom
    eG (TwoBand.Archimedean.conjAut (ι₀.comp τ.toRingHom)) = pf.F_data.conj (eG τ).1 := by
  intro eG ι₀
  have : NeZero pf.M := ⟨pf.hM_prime.ne_zero⟩
  have : Fact pf.M.Prime := ⟨pf.hM_prime⟩
  -- First compute `eG (conjAut ι₀) = (A274721.conjAut k, -1)`.
  have hconj0 : eG (TwoBand.Archimedean.conjAut ι₀) = (spec.base.conjAut, -1) := by
    have h_unram : ¬ (pf.M : ℤ) ∣ NumberField.discr (spec.base.K₀) :=
      (not_mem_ramifiedPrimes_iff spec.base pf.M pf.hM_prime).mp pf.hM_unram
    apply Prod.ext
    · -- First component in `Gal(spec.base.K₀ / ℚ)`
      refine AlgEquiv.ext fun x => ?_
      have h1 := galEMEquiv_fst_apply spec.base pf.hM_prime h_unram (TwoBand.Archimedean.conjAut ι₀) x
      have h2 := congrArg (fun z : EM spec.base pf.M => (z : ℂ)) h1
      simp only [coe_embK₀ToEM] at h2
      have h3 := TwoBand.Archimedean.conjAut_spec ι₀ (embK₀ToEM spec.base pf.M x)
      have h4 : ι₀ (TwoBand.Archimedean.conjAut ι₀ (embK₀ToEM spec.base pf.M x)) =
          ((TwoBand.Archimedean.conjAut ι₀ (embK₀ToEM spec.base pf.M x) : EM spec.base pf.M) : ℂ) := rfl
      have h5 : ι₀ (embK₀ToEM spec.base pf.M x) = (x : ℂ) := rfl
      rw [h4, h5] at h3
      exact Subtype.ext ((h2.trans h3).trans (spec.base.coe_conjAut x).symm)
    · -- Second component in `(ZMod M)ˣ`: `star (zetaMC M) = (zetaMC M) ^ (M - 1)`
      have hζ := isPrimitiveRoot_zetaEM spec.base pf.hM_prime.ne_zero
      have hspec := IsPrimitiveRoot.autToPow_spec ℚ hζ (TwoBand.Archimedean.conjAut ι₀)
      have hstar : TwoBand.Archimedean.conjAut ι₀ (zetaEM spec.base pf.M) = (zetaEM spec.base pf.M) ^ (pf.M - 1) := by
        apply Subtype.ext
        have h3 := TwoBand.Archimedean.conjAut_spec ι₀ (zetaEM spec.base pf.M)
        change ((TwoBand.Archimedean.conjAut ι₀ (zetaEM spec.base pf.M) : EM spec.base pf.M) : ℂ) = _
        change ((TwoBand.Archimedean.conjAut ι₀ (zetaEM spec.base pf.M) : EM spec.base pf.M) : ℂ) = star (zetaMC pf.M) at h3
        rw [h3]
        have hMpos : 1 ≤ pf.M := pf.hM_prime.one_lt.le
        have hpow : (zetaMC pf.M) ^ (pf.M - 1) * zetaMC pf.M = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hMpos]
          exact (isPrimitiveRoot_zetaMC pf.hM_prime.ne_zero).pow_eq_one
        have hnorm : star (zetaMC pf.M) * zetaMC pf.M = 1 := by
          unfold zetaMC
          rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          have harg : starRingEnd ℂ (2 * Real.pi * Complex.I / (pf.M : ℂ)) +
              2 * Real.pi * Complex.I / (pf.M : ℂ) = 0 := by
            simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
              map_natCast]
            ring
          rw [harg, Complex.exp_zero]
        have hne : zetaMC pf.M ≠ 0 := (isPrimitiveRoot_zetaMC pf.hM_prime.ne_zero).ne_zero pf.hM_prime.ne_zero
        have heq_c : star (zetaMC pf.M) = (zetaMC pf.M) ^ (pf.M - 1) :=
          mul_right_cancel₀ hne (hnorm.trans hpow.symm)
        simpa [coe_zetaEM] using heq_c
      have hpow_eq : (zetaEM spec.base pf.M) ^ ((IsPrimitiveRoot.autToPow ℚ hζ (TwoBand.Archimedean.conjAut ι₀) : (ZMod pf.M)ˣ) : ZMod pf.M).val =
          (zetaEM spec.base pf.M) ^ (pf.M - 1) :=
        hspec.trans hstar
      have hval_eq : (((IsPrimitiveRoot.autToPow ℚ hζ (TwoBand.Archimedean.conjAut ι₀) : (ZMod pf.M)ˣ) : ZMod pf.M).val) =
          pf.M - 1 :=
        hζ.pow_inj (ZMod.val_lt _) (Nat.sub_lt pf.hM_prime.pos Nat.one_pos) hpow_eq
      apply Units.ext
      change ((IsPrimitiveRoot.autToPow ℚ hζ (TwoBand.Archimedean.conjAut ι₀) : (ZMod pf.M)ˣ) : ZMod pf.M) = (-1 : ZMod pf.M)
      have hz1 : (((IsPrimitiveRoot.autToPow ℚ hζ (TwoBand.Archimedean.conjAut ι₀) : (ZMod pf.M)ˣ) : ZMod pf.M).val : ZMod pf.M) =
          ((pf.M - 1 : ℕ) : ZMod pf.M) := congrArg (Nat.cast (R := ZMod pf.M)) hval_eq
      rw [ZMod.natCast_zmod_val] at hz1
      rw [hz1, Nat.cast_sub pf.hM_prime.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  -- Now relate `conjAut (ι₀.comp τ.toRingHom)` to `τ⁻¹ * conjAut ι₀ * τ`.
  have hconj_τ : TwoBand.Archimedean.conjAut (ι₀.comp τ.toRingHom) =
      τ⁻¹ * TwoBand.Archimedean.conjAut ι₀ * τ := by
    apply (TwoBand.Archimedean.gal_comp_bijective (ι₀.comp τ.toRingHom)).injective
    ext x
    change (ι₀.comp τ.toRingHom) (TwoBand.Archimedean.conjAut (ι₀.comp τ.toRingHom) x) =
      (ι₀.comp τ.toRingHom) ((τ⁻¹ * TwoBand.Archimedean.conjAut ι₀ * τ) x)
    rw [TwoBand.Archimedean.conjAut_spec]
    have hlhs : (ι₀.comp τ.toRingHom) ((τ⁻¹ * TwoBand.Archimedean.conjAut ι₀ * τ) x) =
        ι₀ (TwoBand.Archimedean.conjAut ι₀ (τ x)) := by
      change ι₀ (τ (τ⁻¹ (TwoBand.Archimedean.conjAut ι₀ (τ x)))) = _
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [hlhs]
    exact (TwoBand.Archimedean.conjAut_spec ι₀ (τ x)).symm
  rw [hconj_τ, map_mul, map_mul, map_inv, hconj0]
  apply Prod.ext
  · rfl
  · change (eG τ).2⁻¹ * (-1) * (eG τ).2 = (-1 : (ZMod pf.M)ˣ)
    rw [mul_comm (eG τ).2⁻¹ (-1), mul_assoc, inv_mul_cancel, mul_one]

/-- Merge adjacent touching reciprocal band pieces of the same label `g` (in sorted order
`b₁.p ≤ b₂.q`) into maximal non-touching bands with strictly positive gaps `b₁.p < b₂.q`. -/
def mergeTouching {G : Type*} (g : G) :
    List (TwoBand.Archimedean.BandPiece G) → List (TwoBand.Archimedean.BandPiece G)
  | [] => []
  | [b] => [b]
  | b₁ :: b₂ :: rest =>
      if h : b₁.p = b₂.q then
        mergeTouching g (⟨b₁.q, b₂.p, g, b₁.hq_pos, b₁.hle.trans (h ▸ b₂.hle)⟩ :: rest)
      else
        b₁ :: mergeTouching g (b₂ :: rest)
termination_by L => L.length

private lemma mergeTouching_head_q {G : Type*} (g : G) (b : TwoBand.Archimedean.BandPiece G)
    (rest : List (TwoBand.Archimedean.BandPiece G)) :
    ∃ b' rest', mergeTouching g (b :: rest) = b' :: rest' ∧ b'.q = b.q := by
  induction rest generalizing b with
  | nil =>
    exact ⟨b, [], by simp [mergeTouching], rfl⟩
  | cons b₂ rest ih =>
    unfold mergeTouching
    split_ifs with h
    · obtain ⟨b', rest', heq, hq⟩ := ih ⟨b.q, b₂.p, g, b.hq_pos, b.hle.trans (h ▸ b₂.hle)⟩
      exact ⟨b', rest', heq, hq⟩
    · exact ⟨b, mergeTouching g (b₂ :: rest), rfl, rfl⟩

private lemma mergeTouching_label {G : Type*} (g : G) :
    ∀ L : List (TwoBand.Archimedean.BandPiece G),
      (∀ b ∈ L, b.label = g) → ∀ b ∈ mergeTouching g L, b.label = g
  | [], _, b, hb => by simp [mergeTouching] at hb
  | [x], hlab, b, hb => by
    simp only [mergeTouching, List.mem_singleton] at hb
    subst hb; exact hlab b (List.mem_singleton_self _)
  | b₁ :: b₂ :: rest, hlab, b, hb => by
    unfold mergeTouching at hb
    split_ifs at hb with h
    · refine mergeTouching_label g _ ?_ b hb
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hrest
      · rfl
      · exact hlab y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
    · rcases List.mem_cons.mp hb with rfl | htail
      · exact hlab b (List.mem_cons_self ..)
      · refine mergeTouching_label g (b₂ :: rest) ?_ b htail
        intro y hy; exact hlab y (List.mem_cons_of_mem _ hy)
termination_by L => L.length

private lemma mergeTouching_chain_strict {G : Type*} (g : G) :
    ∀ L : List (TwoBand.Archimedean.BandPiece G),
      L.IsChain (fun b₁ b₂ => b₁.p ≤ b₂.q) →
      (mergeTouching g L).IsChain (fun b₁ b₂ => b₁.p < b₂.q)
  | [], _ => by simp [mergeTouching]
  | [_], _ => by simp [mergeTouching]
  | b₁ :: b₂ :: rest, hch => by
    have h12 : b₁.p ≤ b₂.q := (List.isChain_cons_cons.mp hch).1
    have hrest : (b₂ :: rest).IsChain (fun x y => x.p ≤ y.q) := (List.isChain_cons_cons.mp hch).2
    unfold mergeTouching
    split_ifs with h
    · refine mergeTouching_chain_strict g _ ?_
      cases rest with
      | nil => simp
      | cons b₃ r' =>
        rw [List.isChain_cons_cons] at hrest ⊢
        exact ⟨hrest.1, hrest.2⟩
    · have hlt : b₁.p < b₂.q := lt_of_le_of_ne h12 h
      have hih := mergeTouching_chain_strict g (b₂ :: rest) hrest
      obtain ⟨b', rest', heq, hq⟩ := mergeTouching_head_q g b₂ rest
      rw [heq] at hih ⊢
      rw [List.isChain_cons_cons]
      exact ⟨hq ▸ hlt, hih⟩
termination_by L => L.length

private lemma chain'_le_of_cons {G : Type*} {b₁ : TwoBand.Archimedean.BandPiece G}
    {rest : List (TwoBand.Archimedean.BandPiece G)}
    (hch : (b₁ :: rest).IsChain (fun x y => x.p ≤ y.q)) :
    ∀ b ∈ rest, b₁.p ≤ b.q := by
  induction rest generalizing b₁ with
  | nil => intro _ h; cases h
  | cons b₂ r' ih =>
    rw [List.isChain_cons_cons] at hch
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hr'
    · exact hch.1
    · exact hch.1.trans (b₂.hle.trans (ih hch.2 b hr'))

private lemma chain'_strict_pair {G : Type*} :
    ∀ (L : List (TwoBand.Archimedean.BandPiece G)),
      L.IsChain (fun x y => x.p < y.q) →
      ∀ (i j : Fin L.length), i < j → (L.get i).p < (L.get j).q
  | [], _, i, _, _ => Fin.elim0 i
  | [_], _, i, j, hij => by
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    exact absurd (Fin.ext (hi.trans hj.symm)) (ne_of_lt hij)
  | b₁ :: b₂ :: rest, hch, i, j, hij => by
    have h12 : b₁.p < b₂.q := (List.isChain_cons_cons.mp hch).1
    have hrest : (b₂ :: rest).IsChain (fun x y => x.p < y.q) := (List.isChain_cons_cons.mp hch).2
    revert hij
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · intro hij; exact absurd hij (lt_irrefl _)
      · intro j' _
        have hlt_all : ∀ b ∈ b₂ :: rest, b₁.p < b.q := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hr
          · exact h12
          · have hch_le : (b₂ :: rest).IsChain (fun x y => x.p ≤ y.q) :=
              hrest.imp (fun _ _ h => h.le)
            exact lt_of_lt_of_le h12 (b₂.hle.trans (chain'_le_of_cons hch_le b hr))
        exact hlt_all ((b₂ :: rest).get j') (List.get_mem ..)
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro hij; exact absurd hij (not_lt.mpr (Fin.zero_le _))
      · intro j' hij
        have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
        exact chain'_strict_pair (b₂ :: rest) hrest i' j' hij'

private lemma mergeTouching_R_append {G : Type*} (g : G) :
    ∀ (L T : List (TwoBand.Archimedean.BandPiece G)),
      TwoBand.Archimedean.R (L ++ T) = TwoBand.Archimedean.R (mergeTouching g L ++ T)
  | [], T => by simp [mergeTouching]
  | [_], T => by simp [mergeTouching]
  | b₁ :: b₂ :: rest, T => by
    unfold mergeTouching
    split_ifs with h
    · have hhead : TwoBand.Archimedean.R ((b₁ :: b₂ :: rest) ++ T) =
          TwoBand.Archimedean.R ((⟨b₁.q, b₂.p, g, b₁.hq_pos, b₁.hle.trans (h ▸ b₂.hle)⟩ :: rest) ++ T) := by
        simp only [List.cons_append, TwoBand.Archimedean.R, List.length_cons, Fin.sum_univ_succ,
          List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ, TwoBand.Archimedean.BandPiece.width]
        linarith
      rw [hhead]
      exact mergeTouching_R_append g _ T
    · have hperm1 : ((b₁ :: b₂ :: rest) ++ T).Perm ((b₂ :: rest) ++ (b₁ :: T)) :=
        (List.perm_middle (l₁ := b₂ :: rest) (l₂ := T) (a := b₁)).symm
      have hperm2 : ((b₁ :: mergeTouching g (b₂ :: rest)) ++ T).Perm
          (mergeTouching g (b₂ :: rest) ++ (b₁ :: T)) :=
        (List.perm_middle (l₁ := mergeTouching g (b₂ :: rest)) (l₂ := T) (a := b₁)).symm
      rw [TwoBand.Archimedean.R_perm hperm1, TwoBand.Archimedean.R_perm hperm2]
      exact mergeTouching_R_append g (b₂ :: rest) (b₁ :: T)
termination_by L => L.length

private lemma mergeTouching_A_c_append {G : Type*} [DecidableEq G] {c : G → G}
    (hc_invol : ∀ σ, c (c σ) = σ) (hc_free : ∀ σ, c σ ≠ σ) (g : G) :
    ∀ (L T : List (TwoBand.Archimedean.BandPiece G)),
      (∀ b ∈ L, b.label = g) →
      L.IsChain (fun x y => x.p ≤ y.q) →
      (∀ x ∈ T, x.label = g → ∀ y ∈ L, x.p ≤ y.q) →
      TwoBand.Archimedean.A_c c (L ++ T) =
        TwoBand.Archimedean.A_c c (mergeTouching g L ++ T)
  | [], T, _, _, _ => by simp [mergeTouching]
  | [_], T, _, _, _ => by simp [mergeTouching]
  | b₁ :: b₂ :: rest, T, hlab, hch, hT => by
    have hb1_lab : b₁.label = g := hlab b₁ (List.mem_cons_self ..)
    have hb2_lab : b₂.label = g := hlab b₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hrest_ch : (b₂ :: rest).IsChain (fun x y => x.p ≤ y.q) := (List.isChain_cons_cons.mp hch).2
    unfold mergeTouching
    split_ifs with h
    · let b₁' : TwoBand.Archimedean.BandPiece G := ⟨b₁.q, b₁.p, g, b₁.hq_pos, b₁.hle⟩
      let b₂' : TwoBand.Archimedean.BandPiece G :=
        ⟨b₁.p, b₂.p, g, lt_of_lt_of_le b₁.hq_pos b₁.hle, h ▸ b₂.hle⟩
      let bM : TwoBand.Archimedean.BandPiece G :=
        ⟨b₁.q, b₂.p, g, b₁.hq_pos, b₁.hle.trans (h ▸ b₂.hle)⟩
      have hb1_eq : b₁ = b₁' := by cases b₁; subst hb1_lab; rfl
      have hb2_eq : b₂ = b₂' := by cases b₂; subst hb2_lab; dsimp only at h; subst h; rfl
      have hdisj_tail : ∀ j : Fin (rest ++ T).length,
          ((rest ++ T).get j).label = g →
          b₂.p ≤ ((rest ++ T).get j).q ∨ ((rest ++ T).get j).p ≤ b₁.q := by
        intro j hj
        have hmem : (rest ++ T).get j ∈ rest ++ T := List.get_mem ..
        rcases List.mem_append.mp hmem with hr | ht
        · left; exact chain'_le_of_cons hrest_ch _ hr
        · right; exact hT _ ht hj b₁ (List.mem_cons_self ..)
      have hsub := TwoBand.Archimedean.A_c_subdivide (c := c) hc_free b₁.hq_pos b₁.hle (h ▸ b₂.hle)
        hdisj_tail
      have hstep : TwoBand.Archimedean.A_c c ((b₁ :: b₂ :: rest) ++ T) =
          TwoBand.Archimedean.A_c c ((bM :: rest) ++ T) := by
        simp only [List.cons_append]
        rw [hb1_eq, hb2_eq]
        exact hsub
      rw [hstep]
      refine mergeTouching_A_c_append hc_invol hc_free g (bM :: rest) T ?_ ?_ ?_
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hr
        · rfl
        · exact hlab b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      · cases rest with
        | nil => simp
        | cons b₃ r' =>
          rw [List.isChain_cons_cons] at hrest_ch ⊢
          exact ⟨hrest_ch.1, hrest_ch.2⟩
      · intro x hx hxg y hy
        rcases List.mem_cons.mp hy with rfl | hr
        · exact hT x hx hxg b₁ (List.mem_cons_self ..)
        · exact hT x hx hxg y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    · have hperm1 : ((b₁ :: b₂ :: rest) ++ T).Perm ((b₂ :: rest) ++ (b₁ :: T)) :=
        (List.perm_middle (l₁ := b₂ :: rest) (l₂ := T) (a := b₁)).symm
      have hperm2 : ((b₁ :: mergeTouching g (b₂ :: rest)) ++ T).Perm
          (mergeTouching g (b₂ :: rest) ++ (b₁ :: T)) :=
        (List.perm_middle (l₁ := mergeTouching g (b₂ :: rest)) (l₂ := T) (a := b₁)).symm
      rw [TwoBand.Archimedean.A_c_perm hc_invol hperm1,
        TwoBand.Archimedean.A_c_perm hc_invol hperm2]
      refine mergeTouching_A_c_append hc_invol hc_free g (b₂ :: rest) (b₁ :: T) ?_ hrest_ch ?_
      · intro b hb; exact hlab b (List.mem_cons_of_mem _ hb)
      · intro x hx hxg y hy
        rcases List.mem_cons.mp hx with rfl | ht
        · exact chain'_le_of_cons hch y hy
        · exact hT x ht hxg y (List.mem_cons_of_mem _ hy)
termination_by L => L.length

/-- Decreasing upper-endpoint total order on `Fin fsp.N_part` (sorting reciprocal pieces
by increasing `q = 1 / hi`). -/
private def pieceHiOrder {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i₁ i₂ : Fin fsp.N_part) : Prop :=
  (fsp.part.piece i₂).hi ≤ (fsp.part.piece i₁).hi

private instance instIsTransPieceHiOrder {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) :
    IsTrans (Fin fsp.N_part) (pieceHiOrder fsp) :=
  ⟨fun _ _ _ h12 h23 => h23.trans h12⟩

private instance instStdAntisymmPieceHiOrder {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) :
    Std.Antisymm (pieceHiOrder fsp) :=
  ⟨fun i₁ i₂ h12 h21 => by
    unfold pieceHiOrder at h12 h21
    by_contra hne
    rcases fsp.hdisj i₁ i₂ hne with hd | hd
    · linarith [(fsp.part.piece i₂).lt]
    · linarith [(fsp.part.piece i₁).lt]⟩

private instance instStdTotalPieceHiOrder {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) :
    Std.Total (pieceHiOrder fsp) :=
  ⟨fun _ _ => le_total _ _⟩

/-- Unmerged sorted list of active reciprocal band pieces of label `g` for leaf `(j, l)`. -/
def leafBandPiecesForRaw {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (g : Gal(EM spec.base pf.M / ℚ)) :
    List (TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ)) :=
  let active : Finset (Fin fsp.N_part) :=
    Finset.univ.filter (fun i => fsp.dLeafNat i g j l = 1)
  let sortedIdx : List (Fin fsp.N_part) :=
    active.sort (pieceHiOrder fsp)
  sortedIdx.map fun i =>
    { q := 1 / (fsp.part.piece i).hi
      p := 1 / (fsp.part.piece i).lo
      label := g
      hq_pos := one_div_pos.mpr (fsp.part.piece i).hi_pos
      hle := (one_div_le_one_div (fsp.part.piece i).hi_pos
        (fsp.part.piece i).pos).mpr (fsp.part.piece i).lt.le }

/-- Maximal non-touching list of reciprocal band pieces of label `g` for leaf `(j, l)`. -/
def leafBandPiecesFor {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (g : Gal(EM spec.base pf.M / ℚ)) :
    List (TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ)) :=
  mergeTouching g (leafBandPiecesForRaw fsp j l g)

/-- Maximal non-touching list of reciprocal band pieces across all `g : Gal(EM spec.base pf.M / ℚ)`
for leaf `(j, l)`. -/
def leafBandPieces {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    List (TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ)) :=
  (Finset.univ : Finset Gal(EM spec.base pf.M / ℚ)).toList.flatMap (leafBandPiecesFor fsp j l)

/-- Unmerged reciprocal band pieces across all `g : Gal(EM spec.base pf.M / ℚ)` for leaf `(j, l)`. -/
def leafBandPiecesRaw {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    List (TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ)) :=
  (Finset.univ : Finset Gal(EM spec.base pf.M / ℚ)).toList.flatMap (leafBandPiecesForRaw fsp j l)

private lemma leafBandPiecesForRaw_label {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (g : Gal(EM spec.base pf.M / ℚ))
    (b : TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ))
    (hb : b ∈ leafBandPiecesForRaw fsp j l g) : b.label = g := by
  rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
  rfl

private lemma leafBandPiecesForRaw_chain {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (g : Gal(EM spec.base pf.M / ℚ)) :
    (leafBandPiecesForRaw fsp j l g).IsChain (fun b₁ b₂ => b₁.p ≤ b₂.q) := by
  unfold leafBandPiecesForRaw
  set active : Finset (Fin fsp.N_part) :=
    Finset.univ.filter (fun i => fsp.dLeafNat i g j l = 1)
  have hpw := active.pairwise_sort (pieceHiOrder fsp)
  have hnodup := active.sort_nodup (pieceHiOrder fsp)
  have hch_idx : (active.sort (pieceHiOrder fsp)).IsChain
      (fun i₁ i₂ => (fsp.part.piece i₂).hi ≤ (fsp.part.piece i₁).lo) := by
    have hpw_strict : (active.sort (pieceHiOrder fsp)).Pairwise
        (fun i₁ i₂ => (fsp.part.piece i₂).hi ≤ (fsp.part.piece i₁).lo) := by
      have hzip := List.Pairwise.and hpw (List.nodup_iff_pairwise_ne.mp hnodup)
      refine hzip.imp ?_
      intro i₁ i₂ ⟨hr, hne⟩
      unfold pieceHiOrder at hr
      rcases fsp.hdisj i₁ i₂ hne with hd | hd
      · exfalso; linarith [(fsp.part.piece i₂).lt]
      · exact hd
    exact hpw_strict.isChain
  rw [List.isChain_map]
  refine hch_idx.imp fun i₁ i₂ hle =>
    (one_div_le_one_div (fsp.part.piece i₁).pos (fsp.part.piece i₂).hi_pos).mpr hle

/-- **Strict positive gap between distinct same-label pieces in `leafBandPieces`:**
every pair of distinct indices in `leafBandPieces fsp j l` sharing the same Galois label
satisfies `b₁.p < b₂.q ∨ b₂.p < b₁.q`. -/
theorem leafBandPieces_strictGap {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    let J := leafBandPieces fsp j l
    ∀ i₁ i₂ : Fin J.length, i₁ ≠ i₂ → (J.get i₁).label = (J.get i₂).label →
      (J.get i₁).p < (J.get i₂).q ∨ (J.get i₂).p < (J.get i₁).q := by
  intro J
  have hflat : ∀ (gs : List Gal(EM spec.base pf.M / ℚ)), gs.Nodup →
      ∀ (i₁ i₂ : Fin (gs.flatMap (leafBandPiecesFor fsp j l)).length),
        i₁ < i₂ →
        ((gs.flatMap (leafBandPiecesFor fsp j l)).get i₁).label =
          ((gs.flatMap (leafBandPiecesFor fsp j l)).get i₂).label →
        ((gs.flatMap (leafBandPiecesFor fsp j l)).get i₁).p <
          ((gs.flatMap (leafBandPiecesFor fsp j l)).get i₂).q := by
    intro gs hnd
    induction gs with
    | nil => intro i₁; exact Fin.elim0 i₁
    | cons g₀ gs ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      let A := leafBandPiecesFor fsp j l g₀
      let B := gs.flatMap (leafBandPiecesFor fsp j l)
      have hA_lab : ∀ b ∈ A, b.label = g₀ :=
        mergeTouching_label g₀ _ (leafBandPiecesForRaw_label fsp j l g₀)
      have hB_lab : ∀ b ∈ B, b.label ≠ g₀ := by
        intro b hb
        rcases List.mem_flatMap.mp hb with ⟨g, hg, hbg⟩
        have hlab := mergeTouching_label g _ (leafBandPiecesForRaw_label fsp j l g) b hbg
        rw [hlab]
        exact fun heq => hnd.1 (heq ▸ hg)
      have hA_ch : A.IsChain (fun b₁ b₂ => b₁.p < b₂.q) :=
        mergeTouching_chain_strict g₀ _ (leafBandPiecesForRaw_chain fsp j l g₀)
      intro i₁ i₂ hij hlab
      change ((A ++ B).get i₁).label = ((A ++ B).get i₂).label at hlab
      change ((A ++ B).get i₁).p < ((A ++ B).get i₂).q
      have hlen : (A ++ B).length = A.length + B.length := List.length_append
      have hi1_lt : i₁.val < A.length + B.length := hlen ▸ i₁.isLt
      have hi2_lt : i₂.val < A.length + B.length := hlen ▸ i₂.isLt
      by_cases h1 : i₁.val < A.length
      · by_cases h2 : i₂.val < A.length
        · have heq1 : (A ++ B).get i₁ = A.get ⟨i₁.val, h1⟩ := by
            simp only [List.get_eq_getElem, List.getElem_append_left h1]
          have heq2 : (A ++ B).get i₂ = A.get ⟨i₂.val, h2⟩ := by
            simp only [List.get_eq_getElem, List.getElem_append_left h2]
          rw [heq1, heq2]
          exact chain'_strict_pair A hA_ch ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩ hij
        · have h1_mem : (A ++ B).get i₁ ∈ A := by
            rw [show (A ++ B).get i₁ = A.get ⟨i₁.val, h1⟩ by
              simp only [List.get_eq_getElem, List.getElem_append_left h1]]
            exact List.get_mem ..
          have h2_ge : A.length ≤ i₂.val := not_lt.mp h2
          have h2_lt : i₂.val - A.length < B.length := by omega
          have h2_mem : (A ++ B).get i₂ ∈ B := by
            rw [show (A ++ B).get i₂ = B.get ⟨i₂.val - A.length, h2_lt⟩ by
              simp only [List.get_eq_getElem, List.getElem_append_right h2_ge]]
            exact List.get_mem ..
          exact absurd (hlab.symm.trans (hA_lab _ h1_mem)) (hB_lab _ h2_mem)
      · have h1_ge : A.length ≤ i₁.val := not_lt.mp h1
        have h2_ge : A.length ≤ i₂.val := h1_ge.trans (le_of_lt hij)
        have h1_lt : i₁.val - A.length < B.length := by omega
        have h2_lt : i₂.val - A.length < B.length := by omega
        have heq1 : (A ++ B).get i₁ = B.get ⟨i₁.val - A.length, h1_lt⟩ := by
          simp only [List.get_eq_getElem, List.getElem_append_right h1_ge]
        have heq2 : (A ++ B).get i₂ = B.get ⟨i₂.val - A.length, h2_lt⟩ := by
          simp only [List.get_eq_getElem, List.getElem_append_right h2_ge]
        rw [heq1, heq2] at hlab ⊢
        exact ih' ⟨i₁.val - A.length, h1_lt⟩ ⟨i₂.val - A.length, h2_lt⟩ (by change i₁.val - A.length < i₂.val - A.length; omega) hlab
  intro i₁ i₂ hne hlab
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left; exact hflat _ (Finset.nodup_toList _) i₁ i₂ hlt hlab
  · right; exact hflat _ (Finset.nodup_toList _) i₂ i₁ hgt hlab.symm

/-- `leafBandPieces` satisfies `Archimedean.DisjointInteriors`. -/
lemma leafBandPieces_disjointInteriors {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    TwoBand.Archimedean.DisjointInteriors (leafBandPieces fsp j l) := by
  intro i₁ i₂ hne hlab
  rcases leafBandPieces_strictGap fsp j l i₁ i₂ hne hlab with h1 | h2
  · exact Or.inl h1.le
  · exact Or.inr h2.le

/-- Exact mass identity `R (leafBandPieces fsp j l) = R_slot pf.F_data (pf.pres.d_leaf j l)`. -/
theorem R_leafBandPieces {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    TwoBand.Archimedean.R (leafBandPieces fsp j l) =
      R_slot pf.F_data (pf.pres.d_leaf j l) := by
  have hR_app : ∀ (A B : List (TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ))),
      TwoBand.Archimedean.R (A ++ B) = TwoBand.Archimedean.R A + TwoBand.Archimedean.R B := by
    intro A B
    induction A with
    | nil => simp [TwoBand.Archimedean.R]
    | cons a A ih =>
      have hcons : ∀ (x : TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ))
          (L : List (TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ))),
          TwoBand.Archimedean.R (x :: L) = x.width + TwoBand.Archimedean.R L := fun x L => by
        unfold TwoBand.Archimedean.R
        simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, Fin.val_zero,
          Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [List.cons_append, hcons, hcons, ih, add_assoc]
  have hmerge_flat : ∀ (gs : List Gal(EM spec.base pf.M / ℚ)),
      TwoBand.Archimedean.R (gs.flatMap (leafBandPiecesForRaw fsp j l)) =
        TwoBand.Archimedean.R (gs.flatMap (leafBandPiecesFor fsp j l)) := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g₀ gs ih =>
      simp only [List.flatMap_cons]
      have h1 := mergeTouching_R_append g₀ (leafBandPiecesForRaw fsp j l g₀)
        (gs.flatMap (leafBandPiecesForRaw fsp j l))
      rw [h1]
      change TwoBand.Archimedean.R (leafBandPiecesFor fsp j l g₀ ++ gs.flatMap (leafBandPiecesForRaw fsp j l)) = _
      rw [hR_app, hR_app, ih]
  rw [leafBandPieces, ← hmerge_flat]
  have hR_flat : ∀ (gs : List Gal(EM spec.base pf.M / ℚ)),
      TwoBand.Archimedean.R (gs.flatMap (leafBandPiecesForRaw fsp j l)) =
        (gs.map (fun g => TwoBand.Archimedean.R (leafBandPiecesForRaw fsp j l g))).sum := by
    intro gs
    induction gs with
    | nil => simp [TwoBand.Archimedean.R]
    | cons g₀ gs ih => rw [List.flatMap_cons, hR_app, ih, List.map_cons, List.sum_cons]
  have hR_raw_g : ∀ g : Gal(EM spec.base pf.M / ℚ),
      TwoBand.Archimedean.R (leafBandPiecesForRaw fsp j l g) =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).width * (fsp.dLeafNat i g j l : ℝ) := by
    intro g
    unfold leafBandPiecesForRaw
    set active : Finset (Fin fsp.N_part) :=
      Finset.univ.filter (fun i => fsp.dLeafNat i g j l = 1)
    let r := pieceHiOrder fsp
    let mkB : Fin fsp.N_part → TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ) := fun i =>
      { q := 1 / (fsp.part.piece i).hi
        p := 1 / (fsp.part.piece i).lo
        label := g
        hq_pos := one_div_pos.mpr (fsp.part.piece i).hi_pos
        hle := (one_div_le_one_div (fsp.part.piece i).hi_pos
          (fsp.part.piece i).pos).mpr (fsp.part.piece i).lt.le }
    have hR_map : ∀ L : List (Fin fsp.N_part),
        TwoBand.Archimedean.R (L.map mkB) = (L.map fun i => (fsp.part.piece i).width).sum := by
      intro L
      induction L with
      | nil => simp [TwoBand.Archimedean.R]
      | cons i L ih =>
        have hcons : TwoBand.Archimedean.R (mkB i :: L.map mkB) =
            (mkB i).width + TwoBand.Archimedean.R (L.map mkB) := by
          unfold TwoBand.Archimedean.R
          simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, Fin.val_zero,
            Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [List.map_cons, hcons, ih, List.map_cons, List.sum_cons]
        rfl
    change TwoBand.Archimedean.R ((active.sort r).map mkB) = _
    rw [hR_map]
    have hsort_sum : ((active.sort r).map fun i => (fsp.part.piece i).width).sum =
        ∑ i ∈ active, (fsp.part.piece i).width := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq active r]; rfl
    rw [hsort_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle1 := fsp.hdLeaf_le i g j l
    by_cases h1 : fsp.dLeafNat i g j l = 1
    · rw [ite_eq_left h1, h1, Nat.cast_one, mul_one]
    · have h0 : fsp.dLeafNat i g j l = 0 := by omega
      rw [ite_eq_right h1, h0, Nat.cast_zero, mul_zero]
  rw [hR_flat]
  have hsum_univ : ((Finset.univ : Finset Gal(EM spec.base pf.M / ℚ)).toList.map
      (fun g => TwoBand.Archimedean.R (leafBandPiecesForRaw fsp j l g))).sum =
      ∑ g : Gal(EM spec.base pf.M / ℚ), TwoBand.Archimedean.R (leafBandPiecesForRaw fsp j l g) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [hsum_univ]
  simp_rw [hR_raw_g]
  rw [Finset.sum_comm]
  have hR_slot := R_slot_eq_sum_width fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
    (pf.pres.d_leaf j l) (fun i g => (fsp.dLeafNat i g j l : ℝ)) fsp.hdisj
    (fun i g u hu => fsp.hdLeaf_on i g j l u hu)
    (fun g u hu => fsp.hdLeaf_out g j l u hu)
  rw [hR_slot]
  refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

set_option maxHeartbeats 800000 in
/-- **Exact archimedean bridge (`A_avg_leafBandPieces`):**
for every leaf `(j, l)`, the averaged reciprocal archimedean kernel `A_avg` on
`leafBandPieces fsp j l` equals `A_Gamma pf.F_data (pf.pres.d_leaf j l)` plus the exact
normalization shift `(1 / 2) * (1 + log (2π)) * R_slot pf.F_data (pf.pres.d_leaf j l)`. -/
theorem A_avg_leafBandPieces {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    TwoBand.Archimedean.A_avg (TwoBand.Archimedean.conjAction (K := EM spec.base pf.M))
        (leafBandPieces fsp j l) =
      A_Gamma pf.F_data (pf.pres.d_leaf j l) +
        (1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi)) * R_slot pf.F_data (pf.pres.d_leaf j l) := by
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  -- Step 1: For EVERY `c : Gal → Gal` that is a free involution, `A_c c (leafBandPieces) = A_c c (leafBandPiecesRaw)`.
  have hA_c_merge : ∀ (c : Gal(EM spec.base pf.M / ℚ) → Gal(EM spec.base pf.M / ℚ)),
      (∀ σ, c (c σ) = σ) → (∀ σ, c σ ≠ σ) →
      TwoBand.Archimedean.A_c c (leafBandPieces fsp j l) =
        TwoBand.Archimedean.A_c c (leafBandPiecesRaw fsp j l) := by
    intro c hc_invol hc_free
    -- Induct on a `Nodup` list `gs` with arbitrary tail `T` containing NO labels from `gs`.
    have hind : ∀ (gs : List Gal(EM spec.base pf.M / ℚ)), gs.Nodup →
        ∀ (T : List (TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ))),
          (∀ x ∈ T, x.label ∉ gs) →
          TwoBand.Archimedean.A_c c (gs.flatMap (leafBandPiecesForRaw fsp j l) ++ T) =
            TwoBand.Archimedean.A_c c (gs.flatMap (leafBandPiecesFor fsp j l) ++ T) := by
      intro gs hnd
      induction gs with
      | nil => intro T _; rfl
      | cons g₀ gs ih =>
        rw [List.nodup_cons] at hnd
        intro T hT
        simp only [List.flatMap_cons, List.append_assoc]
        -- First merge the head chunk `g₀` with tail `gs.flatMap Raw ++ T` (which has no label `g₀`).
        have hno_g0 : ∀ x ∈ gs.flatMap (leafBandPiecesForRaw fsp j l) ++ T, x.label ≠ g₀ := by
          intro x hx
          rcases List.mem_append.mp hx with hgs | ht
          · rcases List.mem_flatMap.mp hgs with ⟨g, hg, hbg⟩
            rw [leafBandPiecesForRaw_label fsp j l g x hbg]
            exact fun heq => hnd.1 (heq ▸ hg)
          · exact fun heq => hT x ht (heq ▸ List.mem_cons_self ..)
        have h1 := mergeTouching_A_c_append hc_invol hc_free g₀
          (leafBandPiecesForRaw fsp j l g₀) (gs.flatMap (leafBandPiecesForRaw fsp j l) ++ T)
          (leafBandPiecesForRaw_label fsp j l g₀)
          (leafBandPiecesForRaw_chain fsp j l g₀)
          (fun x hx hxg => absurd hxg (hno_g0 x hx))
        rw [h1]
        change TwoBand.Archimedean.A_c c (leafBandPiecesFor fsp j l g₀ ++ (gs.flatMap (leafBandPiecesForRaw fsp j l) ++ T)) = _
        -- Permute the merged `g₀` chunk into the tail and apply `ih` to `gs`.
        have hp1 : (leafBandPiecesFor fsp j l g₀ ++ (gs.flatMap (leafBandPiecesForRaw fsp j l) ++ T)).Perm
            (gs.flatMap (leafBandPiecesForRaw fsp j l) ++ (leafBandPiecesFor fsp j l g₀ ++ T)) := by
          rw [← List.append_assoc]
          exact List.Perm.append_right T List.perm_append_comm |>.trans (by rw [List.append_assoc])
        have hp2 : (leafBandPiecesFor fsp j l g₀ ++ (gs.flatMap (leafBandPiecesFor fsp j l) ++ T)).Perm
            (gs.flatMap (leafBandPiecesFor fsp j l) ++ (leafBandPiecesFor fsp j l g₀ ++ T)) := by
          rw [← List.append_assoc]
          exact List.Perm.append_right T List.perm_append_comm |>.trans (by rw [List.append_assoc])
        rw [TwoBand.Archimedean.A_c_perm hc_invol hp1, TwoBand.Archimedean.A_c_perm hc_invol hp2]
        refine ih hnd.2 (leafBandPiecesFor fsp j l g₀ ++ T) fun x hx hmem => ?_
        rcases List.mem_append.mp hx with hg0 | ht
        · have hlab := mergeTouching_label g₀ _ (leafBandPiecesForRaw_label fsp j l g₀) x hg0
          exact hnd.1 (hlab ▸ hmem)
        · exact hT x ht (List.mem_cons_of_mem _ hmem)
    have h0 := hind (Finset.univ : Finset Gal(EM spec.base pf.M / ℚ)).toList (Finset.nodup_toList _) []
      (fun _ hx => by cases hx)
    simpa [leafBandPieces, leafBandPiecesRaw] using h0.symm
  -- Step 2: Permute `leafBandPiecesRaw` to the canonical filtered `Finset.univ` list over `Gal × Fin N_part`.
  let activePairs : Finset (Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part) :=
    Finset.univ.filter (fun p => fsp.dLeafNat p.2 p.1 j l = 1)
  let mkPiece : Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part →
      TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ) := fun p =>
    { q := 1 / (fsp.part.piece p.2).hi
      p := 1 / (fsp.part.piece p.2).lo
      label := p.1
      hq_pos := one_div_pos.mpr (fsp.part.piece p.2).hi_pos
      hle := (one_div_le_one_div (fsp.part.piece p.2).hi_pos
        (fsp.part.piece p.2).pos).mpr (fsp.part.piece p.2).lt.le }
  let J_canon : List (TwoBand.Archimedean.BandPiece Gal(EM spec.base pf.M / ℚ)) :=
    activePairs.toList.map mkPiece
  have hperm_raw : (leafBandPiecesRaw fsp j l).Perm J_canon := by
    let idxList : List (Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part) :=
      (Finset.univ : Finset Gal(EM spec.base pf.M / ℚ)).toList.flatMap fun g =>
        let active := (Finset.univ : Finset (Fin fsp.N_part)).filter (fun i => fsp.dLeafNat i g j l = 1)
        (active.sort (pieceHiOrder fsp)).map (fun i => (g, i))
    have hraw_eq : leafBandPiecesRaw fsp j l = idxList.map mkPiece := by
      unfold leafBandPiecesRaw leafBandPiecesForRaw
      dsimp only [idxList]
      rw [List.map_flatMap]
      congr 1; funext g
      rw [List.map_map]; rfl
    have hidx_nd : idxList.Nodup := by
      dsimp only [idxList]
      refine List.nodup_flatMap.mpr ⟨fun g _ => ?_, ?_⟩
      · refine List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) ?_
        exact Finset.sort_nodup ..
      · refine (Finset.nodup_toList _).imp_of_mem fun {g₁ g₂} _ _ hne x hx₁ hx₂ => ?_
        rcases List.mem_map.mp hx₁ with ⟨i₁, _, rfl⟩
        rcases List.mem_map.mp hx₂ with ⟨i₂, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    have hidx_mem : ∀ p, p ∈ idxList ↔ p ∈ activePairs.toList := by
      intro ⟨g, i⟩
      simp only [idxList, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_map, Prod.mk.injEq, activePairs, Finset.mem_filter]
      constructor
      · rintro ⟨g', i', hi', rfl, rfl⟩
        rw [Finset.mem_sort] at hi'
        exact (Finset.mem_filter.mp hi').2
      · intro h1
        refine ⟨g, i, ?_, rfl, rfl⟩
        rw [Finset.mem_sort]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    rw [hraw_eq]
    exact ((List.perm_ext_iff_of_nodup hidx_nd (Finset.nodup_toList _)).mpr hidx_mem).map mkPiece
  -- Step 3: Evaluate `A_avg` on `J_canon` directly via `twoA_c_eq_half_symm` and `galEMEquivF_conjAut`!
  have hA_avg_canon :
      TwoBand.Archimedean.A_avg (TwoBand.Archimedean.conjAction (K := EM spec.base pf.M))
          (leafBandPieces fsp j l) =
        TwoBand.Archimedean.A_avg (TwoBand.Archimedean.conjAction (K := EM spec.base pf.M)) J_canon := by
    unfold TwoBand.Archimedean.A_avg
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hA_c_merge _ (TwoBand.Archimedean.conjAction_invol σ) (TwoBand.Archimedean.conjAction_free σ),
      TwoBand.Archimedean.A_c_perm (TwoBand.Archimedean.conjAction_invol σ) hperm_raw]
  rw [hA_avg_canon]
  -- Index `J_canon` directly by `Finset` `activePairs` via `Fin J_canon.length ≃ ↥activePairs`.
  have hlen_c : J_canon.length = activePairs.toList.length := List.length_map _
  let eC : Fin J_canon.length ≃ ↥activePairs :=
    (finCongr hlen_c).trans
      { toFun := fun idx => ⟨activePairs.toList.get idx, Finset.mem_toList.mp (List.get_mem ..)⟩
        invFun := fun p =>
          ⟨activePairs.toList.idxOf p.1,
            List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr p.2)⟩
        left_inv := fun idx => Fin.ext (by
          simpa using List.Nodup.idxOf_getElem (Finset.nodup_toList activePairs) idx.val idx.isLt)
        right_inv := fun p => Subtype.ext (by
          simp [List.get_eq_getElem, List.getElem_idxOf]) }
  have hget_c : ∀ idx : Fin J_canon.length, J_canon.get idx = mkPiece (eC idx).1 := fun idx => by
    simp [J_canon, eC, List.get_eq_getElem]
  -- Evaluate `A_c (conjAction σ) J_canon` as a sum over `activePairs`
  have hA_c_eval : ∀ σ : EM spec.base pf.M →+* ℂ,
      TwoBand.Archimedean.A_c (TwoBand.Archimedean.conjAction (K := EM spec.base pf.M) σ) J_canon =
        (1 / 2 : ℝ) * (∑ p ∈ activePairs, TwoBand.Archimedean.singleTerm (mkPiece p)) -
        (1 / 4 : ℝ) * (∑ p ∈ activePairs, ∑ q ∈ activePairs,
          if p ≠ q ∧ p.1 = q.1 then TwoBand.Archimedean.sameKernel (mkPiece p) (mkPiece q) else 0) -
        (1 / 4 : ℝ) * (∑ p ∈ activePairs, ∑ q ∈ activePairs,
          if p ≠ q ∧ p.1 = TwoBand.Archimedean.conjAut σ * q.1
          then TwoBand.Archimedean.conjKernel (mkPiece p) (mkPiece q) else 0) := by
    intro σ
    rw [TwoBand.Archimedean.A_c,
      TwoBand.Archimedean.twoA_c_eq_half_symm (TwoBand.Archimedean.conjAction_invol σ)]
    have hs1 : (∑ i : Fin J_canon.length, TwoBand.Archimedean.singleTerm (J_canon.get i)) =
        ∑ p ∈ activePairs, TwoBand.Archimedean.singleTerm (mkPiece p) := by
      rw [← Finset.sum_coe_sort activePairs (fun p => TwoBand.Archimedean.singleTerm (mkPiece p))]
      exact Finset.sum_equiv eC (by simp) fun i _ => by rw [hget_c i]
    have hs2 : (∑ i : Fin J_canon.length, ∑ i' : Fin J_canon.length,
        if i ≠ i' ∧ (J_canon.get i).label = (J_canon.get i').label
        then TwoBand.Archimedean.sameKernel (J_canon.get i) (J_canon.get i') else 0) =
        ∑ p ∈ activePairs, ∑ q ∈ activePairs,
          if p ≠ q ∧ p.1 = q.1 then TwoBand.Archimedean.sameKernel (mkPiece p) (mkPiece q) else 0 := by
      rw [← Finset.sum_coe_sort activePairs]
      simp_rw [← Finset.sum_coe_sort activePairs]
      refine Finset.sum_equiv eC (by simp) fun i _ =>
        Finset.sum_equiv eC (by simp) fun i' _ => ?_
      rw [hget_c i, hget_c i']
      have hne : i ≠ i' ↔ (eC i).1 ≠ (eC i').1 :=
        ⟨fun h heq => h (eC.injective (Subtype.ext heq)),
         fun h heq => h (congrArg (fun idx => (eC idx).1) heq)⟩
      simp only [mkPiece, hne]
    have hs3 : (∑ i : Fin J_canon.length, ∑ i' : Fin J_canon.length,
        if i ≠ i' ∧ (J_canon.get i).label = TwoBand.Archimedean.conjAction σ (J_canon.get i').label
        then TwoBand.Archimedean.conjKernel (J_canon.get i) (J_canon.get i') else 0) =
        ∑ p ∈ activePairs, ∑ q ∈ activePairs,
          if p ≠ q ∧ p.1 = TwoBand.Archimedean.conjAut σ * q.1
          then TwoBand.Archimedean.conjKernel (mkPiece p) (mkPiece q) else 0 := by
      rw [← Finset.sum_coe_sort activePairs]
      simp_rw [← Finset.sum_coe_sort activePairs]
      refine Finset.sum_equiv eC (by simp) fun i _ =>
        Finset.sum_equiv eC (by simp) fun i' _ => ?_
      rw [hget_c i, hget_c i']
      have hne : i ≠ i' ↔ (eC i).1 ≠ (eC i').1 :=
        ⟨fun h heq => h (eC.injective (Subtype.ext heq)),
         fun h heq => h (congrArg (fun idx => (eC idx).1) heq)⟩
      simp only [mkPiece, TwoBand.Archimedean.conjAction, hne]
    rw [hs1, hs2, hs3]; ring
  -- Average over `σ : EM spec.base pf.M →+* ℂ`, using `galEMEquivF_conjAut` on the `conjKernel` term!
  have hcard_emb : (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨(EMSubfield spec.base pf.M).val.toRingHom⟩).ne'
  have hconj_avg : ∀ (g₁ g₂ : Gal(EM spec.base pf.M / ℚ)),
      (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ)⁻¹ *
        (∑ σ : EM spec.base pf.M →+* ℂ, if g₁ = TwoBand.Archimedean.conjAut σ * g₂ then (1 : ℝ) else 0) =
      ∑ ι : pf.F_data.ConjIdx,
        if pf.F_data.conj ι * eG g₂ = eG g₁ then pf.F_data.conjWeight ι else 0 := by
    intro g₁ g₂
    let ι₀ : EM spec.base pf.M →+* ℂ := (EMSubfield spec.base pf.M).val.toRingHom
    let eEmb : Gal(EM spec.base pf.M / ℚ) ≃ (EM spec.base pf.M →+* ℂ) :=
      Equiv.ofBijective (fun τ => ι₀.comp τ.toRingHom) (TwoBand.Archimedean.gal_comp_bijective ι₀)
    have hcard_eq : Fintype.card (EM spec.base pf.M →+* ℂ) = Fintype.card pf.F_data.G := by
      rw [← Fintype.card_congr eEmb, ← Fintype.card_congr eG.toEquiv]
    rw [← Equiv.sum_comp eEmb]
    have hterm : ∀ τ : Gal(EM spec.base pf.M / ℚ),
        (if g₁ = TwoBand.Archimedean.conjAut (eEmb τ) * g₂ then (1 : ℝ) else 0) =
          if pf.F_data.conj (eG τ).1 * eG g₂ = eG g₁ then (1 : ℝ) else 0 := fun τ => by
      refine if_congr ?_ rfl rfl
      have h1 : g₁ = TwoBand.Archimedean.conjAut (eEmb τ) * g₂ ↔
          eG (TwoBand.Archimedean.conjAut (eEmb τ)) * eG g₂ = eG g₁ := by
        rw [← map_mul]; exact ⟨fun h => by rw [← h], fun h => (eG.injective h).symm⟩
      rw [h1]
      have h2 := galEMEquivF_conjAut pf τ
      change eG (TwoBand.Archimedean.conjAut (eEmb τ)) = pf.F_data.conj (eG τ).1 at h2
      rw [h2]
    simp_rw [hterm]
    rw [← Equiv.sum_comp eG.symm.toEquiv]
    have hrewG : ∀ x : pf.F_data.G,
        (if pf.F_data.conj (eG (eG.symm.toEquiv x)).1 * eG g₂ = eG g₁ then (1 : ℝ) else 0) =
        (if pf.F_data.conj x.1 * eG g₂ = eG g₁ then (1 : ℝ) else 0) := fun x => by
      have hx : eG (eG.symm.toEquiv x) = x := eG.apply_symm_apply x
      rw [hx]
    simp_rw [hrewG]
    have : NeZero pf.M := ⟨pf.hM_prime.ne_zero⟩
    change (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ)⁻¹ *
      ∑ x : Gal(spec.base.K₀ / ℚ) × (ZMod pf.M)ˣ,
        (if pf.F_data.conj x.1 * eG g₂ = eG g₁ then (1 : ℝ) else 0) = _
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x₁ : Gal(spec.base.K₀ / ℚ),
        (∑ _x₂ : (ZMod pf.M)ˣ, if pf.F_data.conj x₁ * eG g₂ = eG g₁ then (1 : ℝ) else 0) =
          (Fintype.card (ZMod pf.M)ˣ : ℝ) *
            if pf.F_data.conj x₁ * eG g₂ = eG g₁ then (1 : ℝ) else 0 := fun x₁ => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    have hcard_prod : (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ) =
        (Fintype.card Gal(spec.base.K₀ / ℚ) : ℝ) * (Fintype.card (ZMod pf.M)ˣ : ℝ) := by
      rw [hcard_eq]
      exact_mod_cast Fintype.card_prod Gal(spec.base.K₀ / ℚ) (ZMod pf.M)ˣ
    have hZ_ne : (Fintype.card (ZMod pf.M)ˣ : ℝ) ≠ 0 := by
      have : NeZero pf.M := ⟨pf.hM_prime.ne_zero⟩
      exact Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
    have hE0_ne : (Fintype.card Gal(spec.base.K₀ / ℚ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
    have hcoef : (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ)⁻¹ * (Fintype.card (ZMod pf.M)ˣ : ℝ) =
        (Fintype.card Gal(spec.base.K₀ / ℚ) : ℝ)⁻¹ := by
      rw [hcard_prod]; field_simp [hZ_ne, hE0_ne]
    rw [hcoef]
    refine Finset.sum_congr rfl fun ι _ => ?_
    change (Fintype.card Gal(spec.base.K₀ / ℚ) : ℝ)⁻¹ *
        (if pf.F_data.conj ι * eG g₂ = eG g₁ then (1 : ℝ) else 0) =
      if pf.F_data.conj ι * eG g₂ = eG g₁ then (Fintype.card Gal(spec.base.K₀ / ℚ) : ℝ)⁻¹ else 0
    split_ifs <;> ring
  -- Expand `A_avg` on `J_canon`
  unfold TwoBand.Archimedean.A_avg
  simp_rw [hA_c_eval]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  have h1_avg : (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ)⁻¹ *
      ((Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ) *
        ((1 / 2 : ℝ) * ∑ p ∈ activePairs, TwoBand.Archimedean.singleTerm (mkPiece p)) -
       (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ) *
        ((1 / 4 : ℝ) * ∑ p ∈ activePairs, ∑ q ∈ activePairs,
          if p ≠ q ∧ p.1 = q.1 then TwoBand.Archimedean.sameKernel (mkPiece p) (mkPiece q) else 0) -
       ∑ σ : EM spec.base pf.M →+* ℂ,
        (1 / 4 : ℝ) * ∑ p ∈ activePairs, ∑ q ∈ activePairs,
          if p ≠ q ∧ p.1 = TwoBand.Archimedean.conjAut σ * q.1
          then TwoBand.Archimedean.conjKernel (mkPiece p) (mkPiece q) else 0) =
      (1 / 2 : ℝ) * (∑ p ∈ activePairs, TwoBand.Archimedean.singleTerm (mkPiece p)) -
      (1 / 4 : ℝ) * (∑ p ∈ activePairs, ∑ q ∈ activePairs,
        if p ≠ q ∧ p.1 = q.1 then TwoBand.Archimedean.sameKernel (mkPiece p) (mkPiece q) else 0) -
      (1 / 4 : ℝ) * (∑ p ∈ activePairs, ∑ q ∈ activePairs,
        (∑ ι : pf.F_data.ConjIdx, if pf.F_data.conj ι * eG q.1 = eG p.1 then pf.F_data.conjWeight ι else 0) *
          TwoBand.Archimedean.conjKernel (mkPiece p) (mkPiece q)) := by
    rw [mul_sub, mul_sub, inv_mul_cancel_left₀ hcard_emb, inv_mul_cancel_left₀ hcard_emb]
    congr 1
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := EM spec.base pf.M →+* ℂ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hne_imp : ∀ σ : EM spec.base pf.M →+* ℂ,
        p.1 = TwoBand.Archimedean.conjAut σ * q.1 → p ≠ q := fun σ hEq hpq => by
      subst hpq
      exact TwoBand.Archimedean.conjAction_free σ p.1 hEq.symm
    have hrew : ∀ σ : EM spec.base pf.M →+* ℂ,
        (if p ≠ q ∧ p.1 = TwoBand.Archimedean.conjAut σ * q.1
          then TwoBand.Archimedean.conjKernel (mkPiece p) (mkPiece q) else 0) =
        (if p.1 = TwoBand.Archimedean.conjAut σ * q.1 then (1 : ℝ) else 0) *
          TwoBand.Archimedean.conjKernel (mkPiece p) (mkPiece q) := fun σ => by
      by_cases h : p.1 = TwoBand.Archimedean.conjAut σ * q.1
      · rw [ite_eq_left ⟨hne_imp σ h, h⟩, ite_eq_left h, one_mul]
      · rw [ite_eq_right (fun hc => h hc.2), ite_eq_right h, zero_mul]
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun σ _ => hrew σ, ← Finset.sum_mul, ← mul_assoc,
      hconj_avg p.1 q.1]
  rw [h1_avg]
  -- Step 4: Compare term-by-term with `A_Gamma_eq_pieceForm` on `(fsp.part.piece ·).lo`, `(fsp.part.piece ·).hi`!
  let ℓ' : Fin fsp.N_part → ℝ := fun i => (fsp.part.piece i).lo
  let r' : Fin fsp.N_part → ℝ := fun i => (fsp.part.piece i).hi
  have hpos' : ∀ i, 0 < ℓ' i := fun i => (fsp.part.piece i).pos
  have hlt' : ∀ i, ℓ' i < r' i := fun i => (fsp.part.piece i).lt
  let qF : pf.F_data.G × Fin fsp.N_part → ℝ := fun s => (fsp.dLeafNat s.2 (eG.symm s.1) j l : ℝ)
  have hd_eq : pf.pres.d_leaf j l = slotProfileOfPieces pf.F_data ℓ' r' qF := by
    funext g u
    unfold slotProfileOfPieces
    by_cases hex : ∃ i : Fin fsp.N_part, u ∈ (fsp.part.piece i : Set ℝ)
    · obtain ⟨i₀, hi₀⟩ := hex
      have h1 := fsp.hdLeaf_on i₀ (eG.symm g) j l u hi₀
      rw [MulEquiv.apply_symm_apply] at h1
      rw [h1, Finset.sum_eq_single i₀]
      · have hmem : u ∈ Set.Ico (ℓ' i₀) (r' i₀) := by rwa [Band.coe_eq] at hi₀
        rw [Set.indicator_of_mem hmem]
      · intro i _ hne
        have hnot : u ∉ Set.Ico (ℓ' i) (r' i) := fun hi => by
          have hi₀' : u ∈ Set.Ico (ℓ' i₀) (r' i₀) := by rwa [Band.coe_eq] at hi₀
          rcases fsp.hdisj i i₀ hne with h12 | h21
          · linarith [hi.2, hi₀'.1]
          · linarith [hi₀'.2, hi.1]
        rw [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · push Not at hex
      have h1 := fsp.hdLeaf_out (eG.symm g) j l u hex
      rw [MulEquiv.apply_symm_apply] at h1
      rw [h1]
      symm
      refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun hi =>
        hex i (by rwa [Band.coe_eq])) _
  rw [hd_eq, A_Gamma_eq_pieceForm pf.F_data ℓ' r' hpos' hlt' fsp.hdisj qF]
  rw [← hd_eq, R_slot_eq_sum_width fsp.part eG (pf.pres.d_leaf j l)
    (fun i g => (fsp.dLeafNat i g j l : ℝ)) fsp.hdisj
    (fun i g u hu => fsp.hdLeaf_on i g j l u hu)
    (fun g u hu => fsp.hdLeaf_out g j l u hu)]
  -- Rewrite `pieceForm` using the bijection `eG × id : Gal × Fin N_part ≃ F_data.G × Fin N_part`
  let eProd : (Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part) ≃ (pf.F_data.G × Fin fsp.N_part) :=
    Equiv.prodCongr eG.toEquiv (Equiv.refl _)
  have hq_01 : ∀ p : Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part,
      qF (eProd p) = if p ∈ activePairs then (1 : ℝ) else 0 := fun p => by
    have hle1 := fsp.hdLeaf_le p.2 p.1 j l
    have hq_val : qF (eProd p) = (fsp.dLeafNat p.2 p.1 j l : ℝ) := by
      simp [qF, eProd]
    rw [hq_val]
    by_cases h1 : fsp.dLeafNat p.2 p.1 j l = 1
    · have hmem : p ∈ activePairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      rw [ite_eq_left hmem, h1, Nat.cast_one]
    · have hnot : p ∉ activePairs := fun hm => h1 (Finset.mem_filter.mp hm).2
      have h0 : fsp.dLeafNat p.2 p.1 j l = 0 := by omega
      rw [ite_eq_right hnot, h0, Nat.cast_zero]
  -- Single-piece identity: `(1/2) * singleTerm (mkPiece p) = archDiagCoeff + (1/2) * (1 + log(2π)) * width`
  have hsingle_id : ∀ p : Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part,
      (1 / 2 : ℝ) * TwoBand.Archimedean.singleTerm (mkPiece p) =
        archDiagCoeff (ℓ' p.2) (r' p.2) +
          (1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi)) * (fsp.part.piece p.2).width := fun p => by
    unfold TwoBand.Archimedean.singleTerm TwoBand.Archimedean.g TwoBand.Archimedean.BandPiece.width
      archDiagCoeff Band.width
    dsimp only [mkPiece, ℓ', r']
    ring
  -- Kernel label-invariance: `sameKernel (mkPiece p) (mkPiece q) = sameKernel (recipBand p.2) (recipBand q.2)`
  have hsame_eq : ∀ p q : Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part,
      TwoBand.Archimedean.sameKernel (mkPiece p) (mkPiece q) =
        TwoBand.Archimedean.sameKernel
          (recipBand (ℓ' p.2) (r' p.2) (hpos' p.2) (hlt' p.2))
          (recipBand (ℓ' q.2) (r' q.2) (hpos' q.2) (hlt' q.2)) := fun _ _ => rfl
  have hconj_eq : ∀ p q : Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part,
      TwoBand.Archimedean.conjKernel (mkPiece p) (mkPiece q) =
        TwoBand.Archimedean.conjKernel
          (recipBand (ℓ' p.2) (r' p.2) (hpos' p.2) (hlt' p.2))
          (recipBand (ℓ' q.2) (r' q.2) (hpos' q.2) (hlt' q.2)) := fun _ _ => rfl
  -- Expand `pieceForm` on `eProd`
  unfold pieceForm
  rw [← Equiv.sum_comp eProd, ← Equiv.sum_comp eProd]
  have hdiag : (∑ p : Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part,
        archDiagCoeff (ℓ' (eProd p).2) (r' (eProd p).2) * qF (eProd p) ^ 2) =
      ∑ p ∈ activePairs, archDiagCoeff (ℓ' p.2) (r' p.2) := by
    rw [← Finset.sum_subset (Finset.subset_univ activePairs)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [hq_01 p, ite_eq_left hp]; simp [eProd]
    · intro p _ hnot
      rw [hq_01 p, ite_eq_right hnot]; ring
  have hR_active : (∑ i : Fin fsp.N_part, (fsp.part.piece i).width *
        ∑ g : Gal(EM spec.base pf.M / ℚ), (fsp.dLeafNat i g j l : ℝ)) =
      ∑ p ∈ activePairs, (fsp.part.piece p.2).width := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    rw [← Finset.sum_subset (Finset.subset_univ activePairs)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have h1 : fsp.dLeafNat p.2 p.1 j l = 1 := (Finset.mem_filter.mp hp).2
      rw [h1, Nat.cast_one, mul_one]
    · intro p _ hnot
      have hle1 := fsp.hdLeaf_le p.2 p.1 j l
      have hne1 : fsp.dLeafNat p.2 p.1 j l ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      have h0 : fsp.dLeafNat p.2 p.1 j l = 0 := by omega
      rw [h0, Nat.cast_zero, mul_zero]
  have hcross : (∑ p : Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part,
        ∑ z : pf.F_data.G × Fin fsp.N_part,
          archCrossCoeff pf.F_data ℓ' r' hpos' hlt' (eProd p) z * qF (eProd p) * qF z) =
      (1 / 2 : ℝ) * (∑ p ∈ activePairs, ∑ q ∈ activePairs,
        if p ≠ q ∧ p.1 = q.1 then TwoBand.Archimedean.sameKernel (mkPiece p) (mkPiece q) else 0) +
      (1 / 2 : ℝ) * (∑ p ∈ activePairs, ∑ q ∈ activePairs,
        (∑ ι : pf.F_data.ConjIdx, if pf.F_data.conj ι * eG q.1 = eG p.1 then pf.F_data.conjWeight ι else 0) *
          TwoBand.Archimedean.conjKernel (mkPiece p) (mkPiece q)) := by
    have hinner : ∀ p : Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part,
        (∑ z : pf.F_data.G × Fin fsp.N_part,
          archCrossCoeff pf.F_data ℓ' r' hpos' hlt' (eProd p) z * qF (eProd p) * qF z) =
        ∑ q : Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part,
          archCrossCoeff pf.F_data ℓ' r' hpos' hlt' (eProd p) (eProd q) * qF (eProd p) * qF (eProd q) :=
      fun p => (Equiv.sum_comp eProd _).symm
    simp_rw [hinner]
    rw [← Finset.sum_subset (Finset.subset_univ activePairs) (fun p _ hnot =>
      Finset.sum_eq_zero fun q _ => by rw [hq_01 p, ite_eq_right hnot]; ring)]
    have hinner_act : ∀ p ∈ activePairs,
        (∑ q : Gal(EM spec.base pf.M / ℚ) × Fin fsp.N_part,
          archCrossCoeff pf.F_data ℓ' r' hpos' hlt' (eProd p) (eProd q) * qF (eProd p) * qF (eProd q)) =
        ∑ q ∈ activePairs, archCrossCoeff pf.F_data ℓ' r' hpos' hlt' (eProd p) (eProd q) := by
      intro p hp
      rw [← Finset.sum_subset (Finset.subset_univ activePairs)]
      · refine Finset.sum_congr rfl fun q hq => by
          rw [hq_01 p, ite_eq_left hp, hq_01 q, ite_eq_left hq]; ring
      · intro q _ hnot
        rw [hq_01 q, ite_eq_right hnot]; ring
    rw [Finset.sum_congr rfl hinner_act, ← mul_add, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hpe : eProd p = (eG p.1, p.2) := rfl
    have hqe : eProd q = (eG q.1, q.2) := rfl
    rw [hpe, hqe]
    unfold archCrossCoeff
    dsimp only
    by_cases hg : p.1 = q.1
    · have heg : eG p.1 = eG q.1 := congrArg eG hg
      rw [ite_eq_left heg]
      have hconj0 : (∑ ι : pf.F_data.ConjIdx,
          if pf.F_data.conj ι * eG q.1 = eG p.1 then pf.F_data.conjWeight ι else 0) = 0 := by
        refine Finset.sum_eq_zero fun ι _ => ite_eq_right fun h => ?_
        rw [heg] at h
        have h1 : pf.F_data.conj ι * eG q.1 = 1 * eG q.1 := by simpa using h
        exact pf.F_data.conj_ne_one ι (mul_right_cancel h1)
      rw [hconj0, zero_mul, add_zero]
      by_cases hi : p.2 = q.2
      · have hpq : p = q := Prod.ext hg hi
        rw [ite_eq_left hi, ite_eq_right (fun hc => hc.1 hpq), mul_zero]
      · have hpq : p ≠ q := fun h => hi (congrArg Prod.snd h)
        rw [ite_eq_right hi, ite_eq_left ⟨hpq, hg⟩, hsame_eq p q]
    · have heg : eG p.1 ≠ eG q.1 := fun h => hg (eG.injective h)
      rw [ite_eq_right heg, ite_eq_right (fun hc => hg hc.2), zero_add, hconj_eq p q, mul_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun ι _ => ?_
      have hiff : pf.F_data.conj ι * eG p.1 = eG q.1 ↔ pf.F_data.conj ι * eG q.1 = eG p.1 := by
        constructor <;> intro h <;> rw [← h, ← mul_assoc, pf.F_data.conj_sq ι, one_mul]
      exact if_congr hiff rfl rfl
  rw [hdiag, hR_active, hcross]
  have hsingle_sum : (1 / 2 : ℝ) * (∑ p ∈ activePairs, TwoBand.Archimedean.singleTerm (mkPiece p)) =
      (∑ p ∈ activePairs, archDiagCoeff (ℓ' p.2) (r' p.2)) +
        (1 / 2 : ℝ) * (1 + Real.log (2 * Real.pi)) * ∑ p ∈ activePairs, (fsp.part.piece p.2).width := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => hsingle_id p
  linarith

/-! ### 1.4 Period-Folded Refinement (`exists_period_refinement`) -/

/-- Half-open bands of a `SlotPartition` are pairwise disjoint (from `disjoint_Ioo`). -/
lemma SlotPartition.disjoint_coe {ι : Type} [Fintype ι] (part : SlotPartition ι)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    Disjoint (part.piece i₁ : Set ℝ) (part.piece i₂ : Set ℝ) := by
  rw [Set.disjoint_left]
  intro y h1 h2
  rw [Band.coe_eq, Set.mem_Ico] at h1 h2
  let m := (max (part.piece i₁).lo (part.piece i₂).lo + min (part.piece i₁).hi (part.piece i₂).hi) / 2
  have hlt : max (part.piece i₁).lo (part.piece i₂).lo < min (part.piece i₁).hi (part.piece i₂).hi :=
    lt_of_le_of_lt (max_le h1.1 h2.1) (lt_min h1.2 h2.2)
  have hm_gt : max (part.piece i₁).lo (part.piece i₂).lo < m := by dsimp [m]; linarith
  have hm_lt : m < min (part.piece i₁).hi (part.piece i₂).hi := by dsimp [m]; linarith
  have hm1 : m ∈ Set.Ioo (part.piece i₁).lo (part.piece i₁).hi :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hm_gt, lt_of_lt_of_le hm_lt (min_le_left _ _)⟩
  have hm2 : m ∈ Set.Ioo (part.piece i₂).lo (part.piece i₂).hi :=
    ⟨lt_of_le_of_lt (le_max_right _ _) hm_gt, lt_of_lt_of_le hm_lt (min_le_right _ _)⟩
  exact Set.disjoint_left.mp (part.disjoint_Ioo i₁ i₂ hne) hm1 hm2

/-- **Period-folded refinement of a finite `SlotPartition` onto a period band `D₀`**
(`D₀.hi = p * D₀.lo`, `D₀.hi ≤ u_min`): constructs a finite disjoint partition `D_k : Fin K_p → Band`
of `D₀`, a maximum shift `S_max : ℕ`, and a table `pieceAt : Fin K_p → Fin (S_max + 1) → Option ι`
so that every `p ^ s * D_k m` lies wholly inside a single `part.piece i` or wholly outside
`⋃ i, part.piece i`, yielding exact `.len` and `.width` folding identities. -/
theorem exists_period_refinement {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Nat.Primes) (part : SlotPartition ι)
    {u_min u_max : ℝ} (_hu_min : 0 < u_min) (_hu_lt : u_min < u_max)
    (hbounds : ∀ i : ι, u_min ≤ (part.piece i).lo ∧ (part.piece i).hi ≤ u_max)
    (D₀ : Band) (hD₀ : Period p D₀) (hD₀_le : D₀.hi ≤ u_min) :
    ∃ (K_p : ℕ) (_hKp : 0 < K_p) (D_k : Fin K_p → Band) (S_max : ℕ)
      (pieceAt : Fin K_p → Fin (S_max + 1) → Option ι),
      (Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ)) ∧
      ((⋃ m : Fin K_p, (D_k m : Set ℝ)) = (D₀ : Set ℝ)) ∧
      (∀ (m : Fin K_p) (s : ℕ), S_max < s →
        ∀ u ∈ (D_k m : Set ℝ), ∀ i : ι, (p.val : ℝ) ^ s * u ∉ (part.piece i : Set ℝ)) ∧
      (∀ (m : Fin K_p) (s : Fin (S_max + 1)),
        match pieceAt m s with
        | some i => ∀ u ∈ (D_k m : Set ℝ), (p.val : ℝ) ^ s.val * u ∈ (part.piece i : Set ℝ)
        | none => ∀ u ∈ (D_k m : Set ℝ), ∀ i : ι, (p.val : ℝ) ^ s.val * u ∉ (part.piece i : Set ℝ)) ∧
      (∀ f : ι → ℝ,
        ∑ m : Fin K_p, (D_k m).len * ∑ s : Fin (S_max + 1), (pieceAt m s).elim 0 f =
          ∑ i : ι, (part.piece i).len * f i) ∧
      (∀ f : ι → ℝ,
        ∑ m : Fin K_p, (D_k m).width *
            ∑ s : Fin (S_max + 1), ((p.val : ℝ) ^ s.val)⁻¹ * (pieceAt m s).elim 0 f =
          ∑ i : ι, (part.piece i).width * f i) := by
  have hp_gt1 : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := zero_lt_one.trans hp_gt1
  -- Step 1: Choose `S_max` so that `u_max ≤ p^(S_max + 1) * D₀.lo`.
  obtain ⟨S_max, hS_max⟩ : ∃ S : ℕ, u_max ≤ (p.val : ℝ) ^ (S + 1) * D₀.lo := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (u_max / D₀.lo) hp_gt1
    refine ⟨N, ?_⟩
    have h1 : u_max / D₀.lo < (p.val : ℝ) ^ (N + 1) :=
      hN.trans (by rw [pow_succ]; nlinarith [pow_pos hp_pos N])
    exact ((div_lt_iff₀ D₀.pos).mp h1).le
  -- Step 2: Collect all folded endpoints `{D₀.lo, D₀.hi}` and `(piece i).lo / p^s`, `(piece i).hi / p^s`
  -- that fall inside `[D₀.lo, D₀.hi]`.
  let rawPts : Finset ℝ :=
    {D₀.lo, D₀.hi} ∪
      (Finset.univ : Finset (ι × Fin (S_max + 1))).biUnion fun x =>
        {(part.piece x.1).lo / (p.val : ℝ) ^ x.2.val,
         (part.piece x.1).hi / (p.val : ℝ) ^ x.2.val}
  let pts : Finset ℝ := rawPts.filter fun t => D₀.lo ≤ t ∧ t ≤ D₀.hi
  have hlo_mem : D₀.lo ∈ pts :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), le_rfl, D₀.lt.le⟩
  have hhi_mem : D₀.hi ∈ pts :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp), D₀.lt.le, le_rfl⟩
  have hpts_card : 2 ≤ pts.card := by
    have hsub : ({D₀.lo, D₀.hi} : Finset ℝ) ⊆ pts := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← Finset.card_pair D₀.lt.ne]
    exact Finset.card_le_card hsub
  let xs : List ℝ := pts.sort (· ≤ ·)
  have hxs_len : 2 ≤ xs.length := by rw [Finset.length_sort]; exact hpts_card
  let K_p : ℕ := xs.length - 1
  have hKp : 0 < K_p := by omega
  have hlen_eq : K_p + 1 = xs.length := by omega
  let x : Fin (K_p + 1) → ℝ := fun idx => xs.get ⟨idx.val, by omega⟩
  have hx_strict : StrictMono x := by
    intro a b hab
    have hpw : xs.Pairwise (· < ·) :=
      ((pts.pairwise_sort (· ≤ ·)).and (List.nodup_iff_pairwise_ne.mp (pts.sort_nodup (· ≤ ·)))).imp
        fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
    exact (List.pairwise_iff_get.mp hpw) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
  have hx_mem : ∀ idx : Fin (K_p + 1), x idx ∈ pts := fun idx =>
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem ..)
  have hx0 : x 0 = D₀.lo := by
    apply le_antisymm
    · obtain ⟨idx, hidx⟩ : ∃ idx : Fin (K_p + 1), x idx = D₀.lo := by
        have hmem : D₀.lo ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr hlo_mem
        obtain ⟨k_i, hk_i, hEq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨k_i, by omega⟩, hEq⟩
      rw [← hidx]; exact hx_strict.monotone (Fin.zero_le idx)
    · exact (Finset.mem_filter.mp (hx_mem 0)).2.1
  have hxLast : x ⟨K_p, Nat.lt_succ_self K_p⟩ = D₀.hi := by
    apply le_antisymm
    · exact (Finset.mem_filter.mp (hx_mem _)).2.2
    · obtain ⟨idx, hidx⟩ : ∃ idx : Fin (K_p + 1), x idx = D₀.hi := by
        have hmem : D₀.hi ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr hhi_mem
        obtain ⟨k_i, hk_i, hEq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨k_i, by omega⟩, hEq⟩
      rw [← hidx]; exact hx_strict.monotone (Nat.lt_succ_iff.mp idx.isLt)
  let D_k : Fin K_p → Band := fun m =>
    ⟨x m.castSucc, x m.succ,
      lt_of_lt_of_le D₀.pos (hx0 ▸ hx_strict.monotone (Fin.zero_le m.castSucc)),
      hx_strict Fin.castSucc_lt_succ⟩
  have hDk_mem : ∀ (m : Fin K_p) (u : ℝ), u ∈ (D_k m : Set ℝ) ↔ x m.castSucc ≤ u ∧ u < x m.succ := by
    intro m u; rfl
  -- Disjointness and union of `D_k`
  have hD_disj : Pairwise fun m₁ m₂ : Fin K_p => Disjoint (D_k m₁ : Set ℝ) (D_k m₂ : Set ℝ) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro u h1 h2
    rw [hDk_mem] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : x m₁.succ ≤ x m₂.castSucc := hx_strict.monotone (Nat.succ_le_of_lt hlt)
      linarith [h1.2, h2.1]
    · have : x m₂.succ ≤ x m₁.castSucc := hx_strict.monotone (Nat.succ_le_of_lt hgt)
      linarith [h2.2, h1.1]
  have hD_union : (⋃ m : Fin K_p, (D_k m : Set ℝ)) = (D₀ : Set ℝ) := by
    ext u
    simp only [Set.mem_iUnion, Band.coe_eq, Set.mem_Ico]
    constructor
    · rintro ⟨m, h1, h2⟩
      exact ⟨(hx0 ▸ hx_strict.monotone (Fin.zero_le m.castSucc)).trans h1,
        h2.trans_le (hxLast ▸ hx_strict.monotone (Nat.lt_succ_iff.mp m.succ.isLt))⟩
    · rintro ⟨hlo, hhi⟩
      have hne : (Finset.univ.filter fun idx : Fin (K_p + 1) => x idx ≤ u).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0.symm ▸ hlo⟩⟩
      let idx := (Finset.univ.filter fun idx : Fin (K_p + 1) => x idx ≤ u).max' hne
      have hidx_le : x idx ≤ u := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      have hidx_lt : idx.val < K_p := by
        by_contra hge; push Not at hge
        have hEq : idx = ⟨K_p, Nat.lt_succ_self K_p⟩ := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp idx.isLt) hge)
        rw [hEq, hxLast] at hidx_le
        linarith
      let m : Fin K_p := ⟨idx.val, hidx_lt⟩
      refine ⟨m, hidx_le, ?_⟩
      by_contra hge; push Not at hge
      have hsucc_mem : m.succ ∈ Finset.univ.filter fun j : Fin (K_p + 1) => x j ≤ u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have := Finset.le_max' _ m.succ hsucc_mem
      have : idx.val + 1 ≤ idx.val := this
      omega
  -- Shifts `s > S_max` miss all pieces
  have hgt_Smax : ∀ (m : Fin K_p) (s : ℕ), S_max < s →
      ∀ u ∈ (D_k m : Set ℝ), ∀ i : ι, (p.val : ℝ) ^ s * u ∉ (part.piece i : Set ℝ) := by
    intro m s hs u hu i hmem
    have huD : u ∈ (D₀ : Set ℝ) := hD_union ▸ Set.mem_iUnion.mpr ⟨m, hu⟩
    rw [Band.coe_eq] at huD hmem
    have hpow : (p.val : ℝ) ^ (S_max + 1) ≤ (p.val : ℝ) ^ s :=
      pow_le_pow_right₀ hp_gt1.le hs
    have hge : u_max ≤ (p.val : ℝ) ^ s * u :=
      hS_max.trans (mul_le_mul hpow huD.1 D₀.pos.le (pow_pos hp_pos s).le)
    linarith [hmem.2, (hbounds i).2]
  -- Dichotomy for every `(m, s, i)`: `p^s * D_k m` is either inside `part.piece i` or disjoint from it.
  have hdich : ∀ (m : Fin K_p) (s : Fin (S_max + 1)) (i : ι),
      (∀ u ∈ (D_k m : Set ℝ), (p.val : ℝ) ^ s.val * u ∈ (part.piece i : Set ℝ)) ∨
      (∀ u ∈ (D_k m : Set ℝ), (p.val : ℝ) ^ s.val * u ∉ (part.piece i : Set ℝ)) := by
    intro m s i
    have hps_pos : 0 < (p.val : ℝ) ^ s.val := pow_pos hp_pos s.val
    have hlo_no_open : ¬ (x m.castSucc < (part.piece i).lo / (p.val : ℝ) ^ s.val ∧
        (part.piece i).lo / (p.val : ℝ) ^ s.val < x m.succ) := by
      rintro ⟨h1, h2⟩
      have ht_mem : (part.piece i).lo / (p.val : ℝ) ^ s.val ∈ pts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, ?_, ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨(i, s), Finset.mem_univ _, by simp⟩
        · exact (hx0 ▸ hx_strict.monotone (Fin.zero_le m.castSucc)).trans h1.le
        · exact h2.le.trans (hxLast ▸ hx_strict.monotone (Nat.lt_succ_iff.mp m.succ.isLt))
      obtain ⟨idx, hidx⟩ : ∃ idx : Fin (K_p + 1), x idx = (part.piece i).lo / (p.val : ℝ) ^ s.val := by
        have hmem : (part.piece i).lo / (p.val : ℝ) ^ s.val ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr ht_mem
        obtain ⟨k_i, hk_i, hEq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨k_i, by omega⟩, hEq⟩
      rw [← hidx] at h1 h2
      have hc1 : m.castSucc < idx := hx_strict.lt_iff_lt.mp h1
      have hc2 : idx < m.succ := hx_strict.lt_iff_lt.mp h2
      have : m.val < idx.val ∧ idx.val < m.val + 1 := ⟨hc1, hc2⟩
      omega
    have hhi_no_open : ¬ (x m.castSucc < (part.piece i).hi / (p.val : ℝ) ^ s.val ∧
        (part.piece i).hi / (p.val : ℝ) ^ s.val < x m.succ) := by
      rintro ⟨h1, h2⟩
      have ht_mem : (part.piece i).hi / (p.val : ℝ) ^ s.val ∈ pts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, ?_, ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨(i, s), Finset.mem_univ _, by simp⟩
        · exact (hx0 ▸ hx_strict.monotone (Fin.zero_le m.castSucc)).trans h1.le
        · exact h2.le.trans (hxLast ▸ hx_strict.monotone (Nat.lt_succ_iff.mp m.succ.isLt))
      obtain ⟨idx, hidx⟩ : ∃ idx : Fin (K_p + 1), x idx = (part.piece i).hi / (p.val : ℝ) ^ s.val := by
        have hmem : (part.piece i).hi / (p.val : ℝ) ^ s.val ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr ht_mem
        obtain ⟨k_i, hk_i, hEq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨k_i, by omega⟩, hEq⟩
      rw [← hidx] at h1 h2
      have hc1 : m.castSucc < idx := hx_strict.lt_iff_lt.mp h1
      have hc2 : idx < m.succ := hx_strict.lt_iff_lt.mp h2
      have : m.val < idx.val ∧ idx.val < m.val + 1 := ⟨hc1, hc2⟩
      omega
    by_cases hA : (part.piece i).lo / (p.val : ℝ) ^ s.val ≤ x m.castSucc
    · by_cases hB : x m.succ ≤ (part.piece i).hi / (p.val : ℝ) ^ s.val
      · left
        intro u hu
        rw [hDk_mem] at hu
        rw [Band.coe_eq, Set.mem_Ico]
        exact ⟨(div_le_iff₀ hps_pos).mp (hA.trans hu.1) |>.trans_eq (mul_comm _ _),
          (mul_comm _ _).trans_lt ((lt_div_iff₀ hps_pos).mp (hu.2.trans_le hB))⟩
      · right
        have hB' : (part.piece i).hi / (p.val : ℝ) ^ s.val ≤ x m.castSucc := by
          by_contra hgt; push Not at hgt
          exact hhi_no_open ⟨hgt, lt_of_not_ge hB⟩
        intro u hu hmem
        rw [hDk_mem] at hu; rw [Band.coe_eq, Set.mem_Ico] at hmem
        have h1 : (part.piece i).hi ≤ (p.val : ℝ) ^ s.val * u := by
          rw [mul_comm]; exact (div_le_iff₀ hps_pos).mp (hB'.trans hu.1)
        linarith [hmem.2]
    · right
      have hA' : x m.succ ≤ (part.piece i).lo / (p.val : ℝ) ^ s.val := by
        by_contra hlt; push Not at hlt
        exact hlo_no_open ⟨lt_of_not_ge hA, hlt⟩
      intro u hu hmem
      rw [hDk_mem] at hu; rw [Band.coe_eq, Set.mem_Ico] at hmem
      have h1 : (p.val : ℝ) ^ s.val * u < (part.piece i).lo := by
        rw [mul_comm]; exact (lt_div_iff₀ hps_pos).mp (hu.2.trans_le hA')
      linarith [hmem.1]
  -- Define `pieceAt m s`
  let pieceAt : Fin K_p → Fin (S_max + 1) → Option ι := fun m s =>
    if h : ∃ i : ι, ∀ u ∈ (D_k m : Set ℝ), (p.val : ℝ) ^ s.val * u ∈ (part.piece i : Set ℝ) then
      some h.choose
    else none
  have hpieceAt_spec : ∀ (m : Fin K_p) (s : Fin (S_max + 1)),
      match pieceAt m s with
      | some i => ∀ u ∈ (D_k m : Set ℝ), (p.val : ℝ) ^ s.val * u ∈ (part.piece i : Set ℝ)
      | none => ∀ u ∈ (D_k m : Set ℝ), ∀ i : ι, (p.val : ℝ) ^ s.val * u ∉ (part.piece i : Set ℝ) := by
    intro m s
    dsimp only [pieceAt]
    split_ifs with h
    · exact h.choose_spec
    · intro u hu i
      rcases hdich m s i with hin | hout
      · exact absurd ⟨i, hin⟩ h
      · exact hout u hu
  -- Exact partition of each `(part.piece i : Set ℝ)` by `{(m, s) | pieceAt m s = some i}`
  have hscaled_part : ∀ i : ι,
      (⋃ ms ∈ Finset.univ.filter (fun ms : Fin K_p × Fin (S_max + 1) => pieceAt ms.1 ms.2 = some i),
        ((D_k ms.1).scale ((p.val : ℝ) ^ ms.2.val) (pow_pos hp_pos ms.2.val) : Set ℝ)) =
      (part.piece i : Set ℝ) := by
    intro i
    ext y
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨m, s⟩, hEq, hy⟩
      rw [Band.coe_eq, Band.scale] at hy
      have hps_pos : 0 < (p.val : ℝ) ^ s.val := pow_pos hp_pos s.val
      let u := y / (p.val : ℝ) ^ s.val
      have hu : u ∈ (D_k m : Set ℝ) := by
        rw [Band.coe_eq, Set.mem_Ico]
        exact ⟨(le_div_iff₀ hps_pos).mpr (by linarith [hy.1]),
          (div_lt_iff₀ hps_pos).mpr (by linarith [hy.2])⟩
      have hspec := hpieceAt_spec m s
      rw [hEq] at hspec
      have := hspec u hu
      rwa [mul_div_cancel₀ _ hps_pos.ne'] at this
    · intro hy
      have hy_lo : u_min ≤ y := (hbounds i).1.trans (by rw [Band.coe_eq] at hy; exact hy.1)
      have hy_hi : y < u_max := lt_of_lt_of_le (by rw [Band.coe_eq] at hy; exact hy.2) (hbounds i).2
      -- Find the unique `s : ℕ` with `p^s * D₀.lo ≤ y < p^(s+1) * D₀.lo = p^s * D₀.hi`.
      have hne_s : (Finset.range (S_max + 1)).filter
          (fun s => (p.val : ℝ) ^ s * D₀.lo ≤ y) |>.Nonempty := by
        refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
        rw [pow_zero, one_mul]
        exact D₀.lt.le.trans (hD₀_le.trans hy_lo)
      let s0 := ((Finset.range (S_max + 1)).filter (fun s => (p.val : ℝ) ^ s * D₀.lo ≤ y)).max' hne_s
      have hs0_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne_s)
      have hs0_lt : s0 < S_max + 1 := Finset.mem_range.mp hs0_mem.1
      have hs0_le : (p.val : ℝ) ^ s0 * D₀.lo ≤ y := hs0_mem.2
      have hs0_hi : y < (p.val : ℝ) ^ s0 * D₀.hi := by
        have hper : D₀.hi = (p.val : ℝ) * D₀.lo := hD₀
        rw [hper, ← mul_assoc, ← pow_succ]
        by_cases hlast : s0 + 1 < S_max + 1
        · by_contra hge; push Not at hge
          have hm : s0 + 1 ∈ (Finset.range (S_max + 1)).filter (fun s => (p.val : ℝ) ^ s * D₀.lo ≤ y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlast, hge⟩
          have := Finset.le_max' _ (s0 + 1) hm
          omega
        · have hs0_eq : s0 = S_max := by omega
          rw [hs0_eq]
          exact hy_hi.trans_le hS_max
      have hps_pos : 0 < (p.val : ℝ) ^ s0 := pow_pos hp_pos s0
      let u := y / (p.val : ℝ) ^ s0
      have huD : u ∈ (D₀ : Set ℝ) := by
        rw [Band.coe_eq, Set.mem_Ico]
        exact ⟨(le_div_iff₀ hps_pos).mpr (by linarith), (div_lt_iff₀ hps_pos).mpr (by linarith)⟩
      rw [← hD_union, Set.mem_iUnion] at huD
      obtain ⟨m, hm⟩ := huD
      let s : Fin (S_max + 1) := ⟨s0, hs0_lt⟩
      have hps_u : (p.val : ℝ) ^ s.val * u = y := mul_div_cancel₀ y hps_pos.ne'
      have hEq : pieceAt m s = some i := by
        have hspec := hpieceAt_spec m s
        cases hpa : pieceAt m s with
        | none =>
          rw [hpa] at hspec
          exact absurd (hps_u.symm ▸ hy) (hspec u hm i)
        | some i' =>
          rw [hpa] at hspec
          congr 1
          by_contra hne
          exact Set.disjoint_left.mp (part.disjoint_coe hne) (hspec u hm) (hps_u.symm ▸ hy)
      refine ⟨(m, s), hEq, ?_⟩
      rw [Band.coe_eq, Set.mem_Ico, Band.lo_scale, Band.hi_scale]
      rw [Band.coe_eq, Set.mem_Ico] at hm
      exact ⟨by dsimp only [u] at hm; rw [mul_comm]; exact (le_div_iff₀ hps_pos).mp hm.1,
        by dsimp only [u] at hm; rw [mul_comm]; exact (div_lt_iff₀ hps_pos).mp hm.2⟩
  -- Pairwise disjointness of `(D_k m).scale (p^s)` across ALL `(m, s)` (using `Period p D₀`!)
  have hscaled_disj : Pairwise fun ms₁ ms₂ : Fin K_p × Fin (S_max + 1) =>
      Disjoint ((D_k ms₁.1).scale ((p.val : ℝ) ^ ms₁.2.val) (pow_pos hp_pos ms₁.2.val) : Set ℝ)
               ((D_k ms₂.1).scale ((p.val : ℝ) ^ ms₂.2.val) (pow_pos hp_pos ms₂.2.val) : Set ℝ) := by
    intro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ hne
    rw [Set.disjoint_left]
    intro y h1 h2
    have hps1 : 0 < (p.val : ℝ) ^ s₁.val := pow_pos hp_pos s₁.val
    have hps2 : 0 < (p.val : ℝ) ^ s₂.val := pow_pos hp_pos s₂.val
    rw [Band.coe_eq, Band.scale, Set.mem_Ico] at h1 h2
    have hD1 : y / (p.val : ℝ) ^ s₁.val ∈ (D_k m₁ : Set ℝ) := by
      rw [Band.coe_eq, Set.mem_Ico]
      exact ⟨(le_div_iff₀ hps1).mpr (by linarith [h1.1]), (div_lt_iff₀ hps1).mpr (by linarith [h1.2])⟩
    have hD2 : y / (p.val : ℝ) ^ s₂.val ∈ (D_k m₂ : Set ℝ) := by
      rw [Band.coe_eq, Set.mem_Ico]
      exact ⟨(le_div_iff₀ hps2).mpr (by linarith [h2.1]), (div_lt_iff₀ hps2).mpr (by linarith [h2.2])⟩
    by_cases hs : s₁ = s₂
    · subst hs
      have hm_ne : m₁ ≠ m₂ := fun hm => hne (Prod.ext hm rfl)
      exact Set.disjoint_left.mp (hD_disj hm_ne) hD1 hD2
    · have hD1_0 : y / (p.val : ℝ) ^ s₁.val ∈ (D₀ : Set ℝ) := hD_union ▸ Set.mem_iUnion.mpr ⟨m₁, hD1⟩
      have hD2_0 : y / (p.val : ℝ) ^ s₂.val ∈ (D₀ : Set ℝ) := hD_union ▸ Set.mem_iUnion.mpr ⟨m₂, hD2⟩
      rw [Band.coe_eq, Set.mem_Ico] at hD1_0 hD2_0
      have hy1_lo : (p.val : ℝ) ^ s₁.val * D₀.lo ≤ y := by
        rw [mul_comm]; exact (le_div_iff₀ hps1).mp hD1_0.1
      have hy1_hi : y < (p.val : ℝ) ^ (s₁.val + 1) * D₀.lo := by
        have hper : D₀.hi = (p.val : ℝ) * D₀.lo := hD₀
        have : y < (p.val : ℝ) ^ s₁.val * D₀.hi := by
          rw [mul_comm]; exact (div_lt_iff₀ hps1).mp hD1_0.2
        rw [hper, ← mul_assoc, ← pow_succ] at this; exact this
      have hy2_lo : (p.val : ℝ) ^ s₂.val * D₀.lo ≤ y := by
        rw [mul_comm]; exact (le_div_iff₀ hps2).mp hD2_0.1
      have hy2_hi : y < (p.val : ℝ) ^ (s₂.val + 1) * D₀.lo := by
        have hper : D₀.hi = (p.val : ℝ) * D₀.lo := hD₀
        have : y < (p.val : ℝ) ^ s₂.val * D₀.hi := by
          rw [mul_comm]; exact (div_lt_iff₀ hps2).mp hD2_0.2
        rw [hper, ← mul_assoc, ← pow_succ] at this; exact this
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hs) with hlt | hgt
      · have : (p.val : ℝ) ^ (s₁.val + 1) * D₀.lo ≤ (p.val : ℝ) ^ s₂.val * D₀.lo :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp_gt1.le hlt) D₀.pos.le
        linarith
      · have : (p.val : ℝ) ^ (s₂.val + 1) * D₀.lo ≤ (p.val : ℝ) ^ s₁.val * D₀.lo :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp_gt1.le hgt) D₀.pos.le
        linarith
  -- Measure folding identities (for both `.len` via `logHaar` and `.width` via `∫ u⁻¹ ∂logHaar`)
  have hlen_piece : ∀ i : ι,
      ∑ ms ∈ Finset.univ.filter (fun ms : Fin K_p × Fin (S_max + 1) => pieceAt ms.1 ms.2 = some i),
        (D_k ms.1).len = (part.piece i).len := by
    intro i
    let S_i := Finset.univ.filter (fun ms : Fin K_p × Fin (S_max + 1) => pieceAt ms.1 ms.2 = some i)
    have hlog := MeasureTheory.measure_biUnion_finset (μ := logHaar)
      (s := S_i) (f := fun ms => ((D_k ms.1).scale ((p.val : ℝ) ^ ms.2.val) (pow_pos hp_pos ms.2.val) : Set ℝ))
      (fun a _ b _ hab => hscaled_disj hab)
      (fun ms _ => ((D_k ms.1).scale _ _).measurableSet)
    rw [hscaled_part i] at hlog
    have htoReal := congrArg ENNReal.toReal hlog
    have hfin : ∀ ms ∈ S_i,
        logHaar (((D_k ms.1).scale ((p.val : ℝ) ^ ms.2.val) (pow_pos hp_pos ms.2.val) : Set ℝ)) ≠ ⊤ :=
      fun ms _ => ((D_k ms.1).scale _ _).logHaar_lt_top.ne
    rw [ENNReal.toReal_sum hfin, ← Measure.real_def, Band.logHaar_real] at htoReal
    rw [htoReal]
    refine Finset.sum_congr rfl fun ms _ => ?_
    rw [← Measure.real_def, Band.logHaar_real, Band.len_scale]
  have hwidth_piece : ∀ i : ι,
      ∑ ms ∈ Finset.univ.filter (fun ms : Fin K_p × Fin (S_max + 1) => pieceAt ms.1 ms.2 = some i),
        (D_k ms.1).width * ((p.val : ℝ) ^ ms.2.val)⁻¹ = (part.piece i).width := by
    intro i
    let S_i := Finset.univ.filter (fun ms : Fin K_p × Fin (S_max + 1) => pieceAt ms.1 ms.2 = some i)
    have hint := MeasureTheory.integral_biUnion_finset (μ := logHaar)
      (f := fun y : ℝ => y⁻¹) (t := S_i)
      (s := fun ms => ((D_k ms.1).scale ((p.val : ℝ) ^ ms.2.val) (pow_pos hp_pos ms.2.val) : Set ℝ))
      (fun ms _ => ((D_k ms.1).scale _ _).measurableSet)
      (fun a _ b _ hab => hscaled_disj hab)
      (fun ms _ => ((D_k ms.1).scale _ _).integrable_inv)
    rw [hscaled_part i, (part.piece i).integral_inv] at hint
    rw [hint]
    refine Finset.sum_congr rfl fun ms _ => ?_
    rw [Band.integral_inv, Band.width_scale, div_eq_mul_inv]
  -- Assemble the two folding sum identities for arbitrary `f : ι → ℝ`
  have hfold_len : ∀ f : ι → ℝ,
      ∑ m : Fin K_p, (D_k m).len * ∑ s : Fin (S_max + 1), (pieceAt m s).elim 0 f =
        ∑ i : ι, (part.piece i).len * f i := by
    intro f
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    have hrew : ∀ ms : Fin K_p × Fin (S_max + 1),
        (D_k ms.1).len * (pieceAt ms.1 ms.2).elim 0 f =
          ∑ i : ι, if pieceAt ms.1 ms.2 = some i then (D_k ms.1).len * f i else 0 := fun ms => by
      cases hpa : pieceAt ms.1 ms.2 with
      | none => simp
      | some i₀ =>
        simp only [Option.elim_some, Option.some.injEq]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne; exact ite_eq_right (Ne.symm hne)
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul, hlen_piece i]
  have hfold_width : ∀ f : ι → ℝ,
      ∑ m : Fin K_p, (D_k m).width *
          ∑ s : Fin (S_max + 1), ((p.val : ℝ) ^ s.val)⁻¹ * (pieceAt m s).elim 0 f =
        ∑ i : ι, (part.piece i).width * f i := by
    intro f
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    have hrew : ∀ ms : Fin K_p × Fin (S_max + 1),
        (D_k ms.1).width * (((p.val : ℝ) ^ ms.2.val)⁻¹ * (pieceAt ms.1 ms.2).elim 0 f) =
          ∑ i : ι, if pieceAt ms.1 ms.2 = some i
            then ((D_k ms.1).width * ((p.val : ℝ) ^ ms.2.val)⁻¹) * f i else 0 := fun ms => by
      cases hpa : pieceAt ms.1 ms.2 with
      | none => simp
      | some i₀ =>
        simp only [Option.elim_some, Option.some.injEq]
        rw [Finset.sum_eq_single i₀]
        · simp [mul_assoc]
        · intro i _ hne; exact ite_eq_right (Ne.symm hne)
        · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul, hwidth_piece i]
  exact ⟨K_p, hKp, D_k, S_max, pieceAt, hD_disj, hD_union, hgt_Smax, hpieceAt_spec,
    hfold_len, hfold_width⟩

end Section1

/-! ## Section 2 · `galEMEquivF` Place Compatibilities & Global Contact Identity (`C_slot = ∑_v n_v C_v`) -/

section Section2

variable {spec : TwoBandSpec}

/-! ### 2.1 Cyclotomic Unit Valuation and Place Compatibilities for `galEMEquivF` -/

/-- The inertia subgroup `v.asIdeal.inertia Gal(K/ℚ)` equals `Frame17.inertiaSubgroup v`. -/
lemma ideal_inertia_eq_inertiaSubgroup {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) :
    v.asIdeal.inertia Gal(K/ℚ) = inertiaSubgroup v := by
  ext σ
  change (∀ x : 𝓞 K, σ • x - x ∈ v.asIdeal) ↔ (∀ x : 𝓞 K, v.abv (σ (x : K) - (x : K)) < 1)
  refine forall_congr' fun x => ?_
  rw [← v.abv_lt_one_iff]
  have hcoe : ((σ • x - x : 𝓞 K) : K) = σ (x : K) - (x : K) :=
    map_sub (algebraMap (𝓞 K) K) (σ • x) x
  rw [hcoe]

/-- Exact cyclotomic product identity `∏_{a=1}^{M-1} (1 - ζ_M^a) = M` in `EM B M`. -/
private lemma prod_one_sub_zetaEM_pow (B : RationalBaseField) {M : ℕ} (hM : M.Prime) :
    ∏ a ∈ Finset.Ico 1 M, ((1 : EM B M) - zetaEM B M ^ a) = (M : EM B M) := by
  have hζ := isPrimitiveRoot_zetaEM B hM.ne_zero
  let ζ : EM B M := zetaEM B M
  -- Factor `X^M - 1 = ∏_{a < M} (X - ζ^a)` in `(EM B M)[X]`.
  have hroots : ∀ a ∈ Finset.range M, Polynomial.IsRoot (Polynomial.X ^ M - 1 : Polynomial (EM B M)) (ζ ^ a) := by
    intro a _
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hinj : Set.InjOn (fun a : ℕ => ζ ^ a) (Finset.range M : Set ℕ) := by
    intro a ha b hb hEq
    exact hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hEq
  have hdvd : (∏ a ∈ Finset.range M, (Polynomial.X - Polynomial.C (ζ ^ a))) ∣
      (Polynomial.X ^ M - 1 : Polynomial (EM B M)) := by
    refine Finset.prod_dvd_of_coprime ?_ (fun a ha => Polynomial.dvd_iff_isRoot.mpr (hroots a ha))
    intro a ha b hb hne
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hne (hinj ha hb h)))
  have hmonic_prod : (∏ a ∈ Finset.range M, (Polynomial.X - Polynomial.C (ζ ^ a))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hmonic_XM : (Polynomial.X ^ M - 1 : Polynomial (EM B M)).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hM.ne_zero
  have hdeg_prod : (∏ a ∈ Finset.range M, (Polynomial.X - Polynomial.C (ζ ^ a))).natDegree = M := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _),
      Finset.sum_congr rfl (fun a _ => Polynomial.natDegree_X_sub_C (ζ ^ a)),
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hdeg_XM : (Polynomial.X ^ M - 1 : Polynomial (EM B M)).natDegree = M :=
    Polynomial.natDegree_X_pow_sub_C
  have hpoly_eq : (∏ a ∈ Finset.range M, (Polynomial.X - Polynomial.C (ζ ^ a))) =
      Polynomial.X ^ M - 1 := by
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq
      exact hmonic_XM.ne_zero hq
    have hq_deg : q.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hq
      rw [hdeg_XM, Polynomial.natDegree_mul hmonic_prod.ne_zero hq_ne, hdeg_prod] at hd
      omega
    have hq_monic : q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hmonic_XM.leadingCoeff, Polynomial.leadingCoeff_mul, hmonic_prod.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg, mul_one]
  -- Split off `a = 0` (`X - 1`) and compare with `(X - 1) * ∑_{j < M} X^j`.
  have hrange : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext a
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hM.pos
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 M := by simp
  have hsplit : (Polynomial.X - 1 : Polynomial (EM B M)) *
      ∏ a ∈ Finset.Ico 1 M, (Polynomial.X - Polynomial.C (ζ ^ a)) =
      (Polynomial.X - 1) * (∑ j ∈ Finset.range M, Polynomial.X ^ j) := by
    calc (Polynomial.X - 1 : Polynomial (EM B M)) *
          ∏ a ∈ Finset.Ico 1 M, (Polynomial.X - Polynomial.C (ζ ^ a))
        = ∏ a ∈ Finset.range M, (Polynomial.X - Polynomial.C (ζ ^ a)) := by
            rw [hrange, Finset.prod_insert h0_not, pow_zero, map_one]
      _ = Polynomial.X ^ M - 1 := hpoly_eq
      _ = (Polynomial.X - 1) * (∑ j ∈ Finset.range M, Polynomial.X ^ j) := by
            simpa [mul_comm] using (geom_sum_mul (Polynomial.X : Polynomial (EM B M)) M).symm
  have hX1_ne : (Polynomial.X - 1 : Polynomial (EM B M)) ≠ 0 :=
    (Polynomial.monic_X_sub_C (1 : EM B M)).ne_zero
  have hquot := mul_left_cancel₀ hX1_ne hsplit
  have hev := congrArg (Polynomial.eval (1 : EM B M)) hquot
  rw [Polynomial.eval_prod, Polynomial.eval_finsetSum] at hev
  simpa [ζ] using hev

/-- Helper: if `ζ` is an `M`-th root of unity and `a ≡ b [MOD M]`, then `ζ ^ a = ζ ^ b`. -/
private lemma pow_eq_pow_of_modEq {R : Type*} [Monoid R] {ζ : R} {M a b : ℕ}
    (hζ : ζ ^ M = 1) (h : a ≡ b [MOD M]) : ζ ^ a = ζ ^ b := by
  have ha : M * (a / M) + a % M = a := Nat.div_add_mod a M
  have hb : M * (b / M) + b % M = b := Nat.div_add_mod b M
  rw [← ha, ← hb, pow_add, pow_add, pow_mul, pow_mul, hζ, one_pow, one_pow, one_mul, one_mul, h]

/-- `zetaEM B M` is integral over `ℤ`. -/
private lemma isIntegral_zetaEM (B : RationalBaseField) {M : ℕ} (hM : M ≠ 0) :
    IsIntegral ℤ (zetaEM B M) :=
  ⟨Polynomial.X ^ M - 1, Polynomial.monic_X_pow_sub_C 1 hM, by
    simp [(isPrimitiveRoot_zetaEM B hM).pow_eq_one]⟩

/-- For prime `M` and every `a ∈ [1, M)`, `v.abv (1 - ζ_M ^ a) = v.abv (1 - ζ_M)` and
`v.abv (1 - ζ_M) ^ (M - 1) = v.abv (M : EM B M)`. -/
private lemma abv_one_sub_zetaEM_pow (B : RationalBaseField) {M : ℕ} (hM : M.Prime)
    (v : FinPlace (EM B M)) :
    (∀ a ∈ Finset.Ico 1 M, v.abv ((1 : EM B M) - zetaEM B M ^ a) = v.abv (1 - zetaEM B M)) ∧
    v.abv ((1 : EM B M) - zetaEM B M) ^ (M - 1) = v.abv (M : EM B M) := by
  have : Fact M.Prime := ⟨hM⟩
  have : NeZero M := ⟨hM.ne_zero⟩
  have hζ := isPrimitiveRoot_zetaEM B hM.ne_zero
  have hle : ∀ a b : ℕ, a ∈ Finset.Ico 1 M → b ∈ Finset.Ico 1 M →
      v.abv ((1 : EM B M) - zetaEM B M ^ b) ≤ v.abv ((1 : EM B M) - zetaEM B M ^ a) := by
    intro a b ha hb
    rw [Finset.mem_Ico] at ha hb
    have ha_ne : (a : ZMod M) ≠ 0 := by
      intro h0
      have hdvd : M ∣ a := (ZMod.natCast_eq_zero_iff a M).mp h0
      exact absurd (Nat.le_of_dvd ha.1 hdvd) (not_le.mpr ha.2)
    let c : ℕ := ((a : ZMod M)⁻¹ * (b : ZMod M)).val
    have hmod : a * c ≡ b [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast [c]
      rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
    have hpow : zetaEM B M ^ b = (zetaEM B M ^ a) ^ c := by
      rw [← pow_mul]
      exact pow_eq_pow_of_modEq hζ.pow_eq_one hmod.symm
    have hfac : (1 : EM B M) - zetaEM B M ^ b =
        (1 - zetaEM B M ^ a) * ∑ j ∈ Finset.range c, (zetaEM B M ^ a) ^ j := by
      rw [hpow]
      have hgs := geom_sum_mul (zetaEM B M ^ a) c
      linear_combination hgs
    have hint_sum : IsIntegral ℤ (∑ j ∈ Finset.range c, (zetaEM B M ^ a) ^ j) :=
      IsIntegral.sum _ fun j _ => ((isIntegral_zetaEM B hM.ne_zero).pow a).pow j
    have hsum_le1 : v.abv (∑ j ∈ Finset.range c, (zetaEM B M ^ a) ^ j) ≤ 1 :=
      (FinPlace.isIntegral_iff _).mp hint_sum v
    rw [hfac, map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) hsum_le1
  have h1_mem : 1 ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨le_rfl, hM.one_lt⟩
  have heq : ∀ a ∈ Finset.Ico 1 M,
      v.abv ((1 : EM B M) - zetaEM B M ^ a) = v.abv (1 - zetaEM B M) := fun a ha => by
    have h1 := hle 1 a h1_mem ha
    have h2 := hle a 1 ha h1_mem
    rw [pow_one] at h1 h2
    exact le_antisymm h1 h2
  refine ⟨heq, ?_⟩
  have hprod := congrArg v.abv (prod_one_sub_zetaEM_pow B hM)
  rw [map_prod] at hprod
  rw [Finset.prod_congr rfl (fun a ha => heq a ha), Finset.prod_const, Nat.card_Ico] at hprod
  exact hprod

/-- At any finite place `v : FinPlace K`, `v.abv (m : K) = 1` whenever `v.resPrime.val ∤ m`. -/
private lemma abv_natCast_eq_one_of_not_dvd {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) {m : ℕ} (hndvd : ¬ v.resPrime.val ∣ m) :
    v.abv (m : K) = 1 := by
  have hle1 : v.abv (m : K) ≤ 1 := v.abv_le_one (m : 𝓞 K)
  have hnot_lt : ¬ v.abv (m : K) < 1 := by
    intro hlt
    have hmem : (m : 𝓞 K) ∈ v.asIdeal := (v.abv_lt_one_iff (m : 𝓞 K)).mp hlt
    have hmemZ : (m : ℤ) ∈ v.asIdeal.under ℤ := by
      simpa [Ideal.mem_comap] using hmem
    rw [v.under_int, Ideal.mem_span_singleton] at hmemZ
    exact hndvd (Int.natCast_dvd.mp hmemZ)
  exact le_antisymm hle1 (not_lt.mp hnot_lt)

/-- At any finite place `v : FinPlace K`, `v.abv (v.resPrime.val : K) = (v.resPrime.val : ℝ)⁻¹`. -/
private lemma abv_resPrime_eq_inv {K : Type} [Field K] [NumberField K] (v : FinPlace K) :
    v.abv (v.resPrime.val : K) = (v.resPrime.val : ℝ)⁻¹ :=
  v.abv_resPrime

/-- For any `v : FinPlace K`, `frob v ∈ decompSubgroup v`. -/
private lemma frob_mem_decompSubgroup {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (v : FinPlace K) : frob v ∈ decompSubgroup v := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  apply Ideal.ext
  intro x
  rw [FinPlace.mem_comap_asIdeal, ← v.abv_lt_one_iff, ← v.abv_lt_one_iff]
  change v.abv (frob v (x : K)) < 1 ↔ v.abv (x : K) < 1
  have hf := frob_spec v x
  have hp_pos : 0 < v.resPrime.val := v.resPrime.property.pos
  have hpow_lt : v.abv ((x : K) ^ v.resPrime.val) < 1 ↔ v.abv (x : K) < 1 := by
    rw [map_pow]
    constructor
    · intro h
      by_contra hge; push Not at hge
      exact not_lt.mpr (one_le_pow₀ hge) h
    · intro h
      exact pow_lt_one₀ (v.abv.nonneg _) h hp_pos.ne'
  constructor
  · intro hlt
    rw [← hpow_lt]
    have heq : (x : K) ^ v.resPrime.val = frob v (x : K) - (frob v (x : K) - (x : K) ^ v.resPrime.val) := by
      ring
    rw [heq, sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans_lt ?_
    rw [map_neg_eq_map]
    exact max_lt hlt hf
  · intro hlt
    have hlt_p : v.abv ((x : K) ^ v.resPrime.val) < 1 := hpow_lt.mpr hlt
    have heq : frob v (x : K) = (frob v (x : K) - (x : K) ^ v.resPrime.val) + (x : K) ^ v.resPrime.val := by
      ring
    rw [heq]
    exact (v.isNonarchimedean _ _).trans_lt (max_lt hf hlt_p)

/-- Any element of `decompSubgroup v` normalizes `inertiaSubgroup v`. -/
private lemma conj_mem_inertiaSubgroup {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {τ σ : Gal(K/ℚ)}
    (hτ : τ ∈ decompSubgroup v) (hσ : σ ∈ inertiaSubgroup v) :
    τ * σ * τ⁻¹ ∈ inertiaSubgroup v := by
  intro x
  have h1 : (τ * σ * τ⁻¹) (x : K) - (x : K) = τ (σ (τ⁻¹ (x : K)) - τ⁻¹ (x : K)) := by
    simp only [AlgEquiv.mul_apply, map_sub]
    have hcancel : τ (τ⁻¹ (x : K)) = (x : K) := by
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [hcancel]
  rw [h1, abv_apply_of_mem_decompSubgroup hτ]
  exact hσ (τ⁻¹ • x)

/-- Canonical `PlaceIdx` in `pf.F_data` corresponding to `v : FinPlace (EM spec.base pf.M)`. -/
def placeIdxOf (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    pf.F_data.PlaceIdx v.resPrime.val :=
  ⟨v.comap (embK₀ToEM spec.base pf.M), mem_pPlaces.mpr
    (congrArg Subtype.val (FinPlace.resPrime_comap (embK₀ToEM spec.base pf.M) v))⟩

/-- Helper: transporting a subtype along an index equality preserves `.1`. -/
private lemma subst_subtype_val {α : Type*} {P : ℕ → α → Prop} {a b : ℕ} (h : a = b)
    (x : {u : α // P a u}) : (h ▸ x : {u : α // P b u}).1 = x.1 := by
  subst h; rfl

/-- Fieldwise unpacking of `(F₀.adjoinCyclotomic M ...).place q w` when `q = M`. -/
private lemma adjoinCyclotomic_place_at_M_fields (F₀ : BaseFieldData) {M : ℕ} (hM : M.Prime)
    (hodd : M ≠ 2) (hu : M ∉ F₀.ramifiedPrimes) {q : ℕ} (hq : q = M) (w : F₀.PlaceIdx q) :
    let F := F₀.adjoinCyclotomic M hM hodd hu
    let pl := F.place q w
    (∀ σ : F.G, σ ∈ pl.inertia ↔ σ.1 = 1) ∧
    Fintype.card pl.inertia = M - 1 ∧
    pl.frob = ((F₀.place M (hq ▸ w)).frob, 1) ∧
    (∀ σ : F.G, pl.contactWeight σ =
      if σ.1 = 1 ∧ σ.2 ≠ 1 then Real.log M / ((M : ℝ) - 1) else 0) := by
  have : Fact M.Prime := ⟨hM⟩
  have : NeZero M := ⟨hM.ne_zero⟩
  subst hq
  have hI_mem : ∀ σ : (F₀.adjoinCyclotomic q hM hodd hu).G,
      σ ∈ ((F₀.adjoinCyclotomic q hM hodd hu).place q w).inertia ↔ σ.1 = 1 := fun σ => by
    simp only [BaseFieldData.adjoinCyclotomic, BaseFieldData.adjoinPlaceAtM]
    constructor
    · rintro ⟨u, _, hEq⟩; rw [← hEq]; rfl
    · intro h1; exact ⟨σ.2, Subgroup.mem_top _, Prod.ext h1.symm rfl⟩
  refine ⟨hI_mem, ?_, ?_, fun σ => ?_⟩
  · have hcard_eq : Fintype.card (((F₀.adjoinCyclotomic q hM hodd hu).place q w).inertia) =
        Fintype.card (ZMod q)ˣ :=
      Fintype.card_congr
        { toFun := fun x => x.1.2
          invFun := fun u => ⟨(1, u), (hI_mem (1, u)).mpr rfl⟩
          left_inv := fun ⟨⟨g₁, u⟩, hu⟩ => Subtype.ext (Prod.ext ((hI_mem (g₁, u)).mp hu).symm rfl)
          right_inv := fun _ => rfl }
    rw [hcard_eq, ZMod.card_units_eq_totient, Nat.totient_prime hM]
  · simp [BaseFieldData.adjoinCyclotomic, BaseFieldData.adjoinPlaceAtM]
  · simp [BaseFieldData.adjoinCyclotomic, BaseFieldData.adjoinPlaceAtM]

/-- Fieldwise unpacking of `(F₀.adjoinCyclotomic M ...).place q w` when `q` is prime and `q ≠ M`. -/
private lemma adjoinCyclotomic_place_ne_M_fields (F₀ : BaseFieldData) {M : ℕ} (hM : M.Prime)
    (hodd : M ≠ 2) (hu : M ∉ F₀.ramifiedPrimes) {q : ℕ} (hqP : q.Prime) (hq : q ≠ M)
    (w : F₀.PlaceIdx q) :
    let F := F₀.adjoinCyclotomic M hM hodd hu
    let pl := F.place q w
    (∀ σ : F.G, σ ∈ pl.inertia ↔ σ.1 ∈ (F₀.place q w).inertia ∧ σ.2 = 1) ∧
    Fintype.card pl.inertia = Fintype.card (F₀.place q w).inertia ∧
    pl.frob.1 = (F₀.place q w).frob ∧
    ((pl.frob.2 : ZMod M)) = (q : ZMod M) ∧
    (∀ σ : F.G, pl.contactWeight σ =
      if σ.2 = 1 then (F₀.place q w).contactWeight σ.1 else 0) := by
  have hI_mem : ∀ σ : (F₀.adjoinCyclotomic M hM hodd hu).G,
      σ ∈ ((F₀.adjoinCyclotomic M hM hodd hu).place q w).inertia ↔
      σ.1 ∈ (F₀.place q w).inertia ∧ σ.2 = 1 := fun σ => by
    simp only [BaseFieldData.adjoinCyclotomic, dite_eq_right hq]
    constructor
    · rintro ⟨g, hg, hEq⟩
      rw [← hEq]; exact ⟨hg, rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨σ.1, h1, Prod.ext rfl h2.symm⟩
  refine ⟨hI_mem, ?_, ?_, ?_, fun σ => ?_⟩
  · exact Fintype.card_congr
      { toFun := fun x => ⟨x.1.1, ((hI_mem x.1).mp x.2).1⟩
        invFun := fun g => ⟨(g.1, 1), (hI_mem (g.1, 1)).mpr ⟨g.2, rfl⟩⟩
        left_inv := fun ⟨⟨g₁, u⟩, hu⟩ => Subtype.ext (Prod.ext rfl ((hI_mem (g₁, u)).mp hu).2.symm)
        right_inv := fun _ => rfl }
  · simp [BaseFieldData.adjoinCyclotomic, hq]
  · simp [BaseFieldData.adjoinCyclotomic, hq, hqP]
  · simp [BaseFieldData.adjoinCyclotomic, hq]

/-- **Place compatibility theorem for `galEMEquivF`:** at EVERY finite place `v : FinPlace (EM spec.base pf.M)`
(both `v.resPrime.val ≠ pf.M` and `v.resPrime.val = pf.M`), `eG = galEMEquivF ...` identifies:
1. `v.asIdeal.inertia Gal(E/ℚ)` with `(pf.F_data.place v.resPrime.val (placeIdxOf pf v)).inertia`,
2. `v.e` with `Fintype.card (pf.F_data.place v.resPrime.val (placeIdxOf pf v)).inertia`,
3. `frob v` with the exact Frobenius coset `(pf.F_data.place ...).frob * I_F`, and
4. the uniformizer contact weight `-log |ϖ - σ ϖ|_v` with `(pf.F_data.place ...).contactWeight (eG σ)`. -/
theorem galEMEquivF_place_compat (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
    let p := v.resPrime
    let pl := pf.F_data.place p.val (placeIdxOf pf v)
    (∀ σ : Gal(EM spec.base pf.M / ℚ), σ ∈ v.asIdeal.inertia Gal(EM spec.base pf.M / ℚ) ↔ eG σ ∈ pl.inertia) ∧
    v.e = Fintype.card pl.inertia ∧
    (∃ ι ∈ pl.inertia, eG (frob v) = pl.frob * ι) ∧
    (∃ ϖ : 𝓞 (EM spec.base pf.M), v.abv (ϖ : EM spec.base pf.M) = v.step⁻¹ ∧
      ∀ σ : Gal(EM spec.base pf.M / ℚ), σ ∈ v.asIdeal.inertia Gal(EM spec.base pf.M / ℚ) → σ ≠ 1 →
        -Real.log (v.abv ((ϖ : EM spec.base pf.M) - σ (ϖ : EM spec.base pf.M))) = pl.contactWeight (eG σ)) := by
  intro eG p pl
  have : Fact pf.M.Prime := ⟨pf.hM_prime⟩
  have : NeZero pf.M := ⟨pf.hM_prime.ne_zero⟩
  have h_unram : ¬ (pf.M : ℤ) ∣ NumberField.discr (spec.base.K₀) :=
    (not_mem_ramifiedPrimes_iff spec.base pf.M pf.hM_prime).mp pf.hM_unram
  let e0 : Gal(EM spec.base pf.M / ℚ) ≃* Gal(spec.base.K₀ / ℚ) × (ZMod pf.M)ˣ :=
    galEMEquiv spec.base pf.hM_prime h_unram
  let v₀ : FinPlace (spec.base.K₀) := v.comap (embK₀ToEM spec.base pf.M)
  have hv₀_p : v₀.resPrime = p := FinPlace.resPrime_comap (embK₀ToEM spec.base pf.M) v
  -- Basic restriction property: if `σ ∈ inertiaSubgroup v`, then `(e0 σ).1 ∈ inertiaSubgroup v₀`.
  have hfst_inertia : ∀ σ ∈ inertiaSubgroup v, (e0 σ).1 ∈ inertiaSubgroup v₀ := by
    intro σ hσ x
    let xE : 𝓞 (EM spec.base pf.M) := RingOfIntegers.mapRingHom (embK₀ToEM spec.base pf.M) x
    have h1 : v₀.abv ((e0 σ).1 (x : spec.base.K₀) - (x : spec.base.K₀)) =
        v.abv (σ (xE : EM spec.base pf.M) - (xE : EM spec.base pf.M)) := by
      rw [FinPlace.abv_comap, map_sub, galEMEquiv_fst_apply spec.base pf.hM_prime h_unram σ (x : spec.base.K₀)]
      rfl
    rw [h1]
    exact hσ xE
  -- Basic Frobenius restriction property: `(frob v₀)⁻¹ * (e0 (frob v)).1 ∈ inertiaSubgroup v₀`.
  have hfst_frob : (frob v₀)⁻¹ * (e0 (frob v)).1 ∈ inertiaSubgroup v₀ := by
    intro x
    have hf₀_dec : frob v₀ ∈ decompSubgroup v₀ := frob_mem_decompSubgroup v₀
    have hrew : ((frob v₀)⁻¹ * (e0 (frob v)).1) (x : spec.base.K₀) - (x : spec.base.K₀) =
        (frob v₀)⁻¹ ((e0 (frob v)).1 (x : spec.base.K₀) - frob v₀ (x : spec.base.K₀)) := by
      rw [AlgEquiv.mul_apply, map_sub]
      have hc : (frob v₀)⁻¹ (frob v₀ (x : spec.base.K₀)) = (x : spec.base.K₀) := by
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      rw [hc]
    rw [hrew, abv_apply_of_mem_decompSubgroup (Subgroup.inv_mem _ hf₀_dec)]
    have hsplit : (e0 (frob v)).1 (x : spec.base.K₀) - frob v₀ (x : spec.base.K₀) =
        ((e0 (frob v)).1 (x : spec.base.K₀) - (x : spec.base.K₀) ^ v₀.resPrime.val) -
          (frob v₀ (x : spec.base.K₀) - (x : spec.base.K₀) ^ v₀.resPrime.val) := by ring
    rw [hsplit, sub_eq_add_neg]
    refine (v₀.isNonarchimedean _ _).trans_lt ?_
    rw [map_neg_eq_map]
    refine max_lt ?_ (frob_spec v₀ x)
    let xE : 𝓞 (EM spec.base pf.M) := RingOfIntegers.mapRingHom (embK₀ToEM spec.base pf.M) x
    have h1 : v₀.abv ((e0 (frob v)).1 (x : spec.base.K₀) - (x : spec.base.K₀) ^ v₀.resPrime.val) =
        v.abv (frob v (xE : EM spec.base pf.M) - (xE : EM spec.base pf.M) ^ p.val) := by
      rw [FinPlace.abv_comap, map_sub, map_pow, galEMEquiv_fst_apply spec.base pf.hM_prime h_unram, hv₀_p]
      rfl
    rw [h1]
    exact frob_spec v xE
  have hζ := isPrimitiveRoot_zetaEM spec.base pf.hM_prime.ne_zero
  have hζ_abv := abv_one_sub_zetaEM_pow spec.base pf.hM_prime v
  have hζ_abv1 : v.abv (zetaEM spec.base pf.M) = 1 := by
    have hpow := congrArg v.abv hζ.pow_eq_one
    rw [map_pow, map_one] at hpow
    have hle : v.abv (zetaEM spec.base pf.M) ≤ 1 := (FinPlace.isIntegral_iff _).mp (isIntegral_zetaEM spec.base pf.hM_prime.ne_zero) v
    by_contra hne
    have hlt : v.abv (zetaEM spec.base pf.M) < 1 := lt_of_le_of_ne hle hne
    exact (pow_lt_one₀ (v.abv.nonneg _) hlt pf.hM_prime.ne_zero).ne hpow
  -- Case split on `p.val = pf.M` vs `p.val ≠ pf.M`.
  by_cases hpM : p.val = pf.M
  · -- **Case 1: `p.val = pf.M` (tamely ramified cyclotomic prime)**
    obtain ⟨hpl_I, hcard_pl, hpl_frob, hpl_cw⟩ := adjoinCyclotomic_place_at_M_fields
      (baseFieldData spec.base) pf.hM_prime pf.hM_odd pf.hM_unram hpM (placeIdxOf pf v)
    -- `v₀` is unramified in `spec.base.K₀` since `M ∉ ramifiedPrimes`.
    have hv₀_unram : ¬ (v₀.resPrime.val : ℤ) ∣ NumberField.discr (spec.base.K₀) := by
      rw [hv₀_p, hpM]; exact h_unram
    have hI₀_bot : inertiaSubgroup v₀ = ⊥ := inertiaSubgroup_eq_bot_of_not_dvd_discr hv₀_unram
    have hsub : ∀ σ ∈ inertiaSubgroup v, eG σ ∈ pl.inertia := by
      intro σ hσ
      have h1 : (e0 σ).1 = 1 := Subgroup.mem_bot.mp (hI₀_bot ▸ hfst_inertia σ hσ)
      exact (hpl_I (eG σ)).mpr h1
    -- Compute `v.abv (1 - ζ_M) ^ (M - 1) = M⁻¹` to get `M - 1 ≤ v.e` and `1 - ζ_M` is a uniformizer!
    have hM_abv : v.abv (pf.M : EM spec.base pf.M) = (pf.M : ℝ)⁻¹ := by
      have h1 := abv_resPrime_eq_inv v
      change v.abv (p.val : EM spec.base pf.M) = (p.val : ℝ)⁻¹ at h1
      rwa [hpM] at h1
    have hpow_abv : v.abv ((1 : EM spec.base pf.M) - zetaEM spec.base pf.M) ^ (pf.M - 1) = (pf.M : ℝ)⁻¹ :=
      hζ_abv.2.trans hM_abv
    let ϖM : 𝓞 (EM spec.base pf.M) := ⟨1 - zetaEM spec.base pf.M,
      (isIntegral_one (R := ℤ)).sub (isIntegral_zetaEM spec.base pf.hM_prime.ne_zero)⟩
    have hϖM_coe : (ϖM : EM spec.base pf.M) = 1 - zetaEM spec.base pf.M := rfl
    have hϖM_ne : (ϖM : EM spec.base pf.M) ≠ 0 := by
      intro h0
      have h1 : zetaEM spec.base pf.M = 1 := (sub_eq_zero.mp h0).symm
      exact hζ.ne_one pf.hM_prime.one_lt h1
    have hϖM_lt1 : v.abv (ϖM : EM spec.base pf.M) < 1 := by
      by_contra hge; push Not at hge
      have h1 : (1 : ℝ) ≤ (pf.M : ℝ)⁻¹ := by
        rw [← hpow_abv]; exact one_le_pow₀ hge
      have hM1 : (1 : ℝ) < (pf.M : ℝ) := by exact_mod_cast pf.hM_prime.one_lt
      have hlt : (pf.M : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM1
      linarith
    -- Write `v.abv ϖM = v.step ^ (-k_v)` with `1 ≤ k_v`.
    have hstep_eq := v.abv_eq_step hϖM_ne
    set n_val : ℤ := WithZero.log (v.valuation (EM spec.base pf.M) (ϖM : EM spec.base pf.M))
    have hn_neg : n_val < 0 := by
      by_contra hge; push Not at hge
      have h1 : (1 : ℝ) ≤ v.step ^ n_val := one_le_zpow₀ v.one_lt_step.le hge
      rw [← hstep_eq] at h1
      linarith
    have hstep_pow : v.step ^ (n_val * ((pf.M - 1 : ℕ) : ℤ)) = v.step ^ (-(v.e : ℤ)) := by
      rw [zpow_mul, zpow_natCast, ← hstep_eq, hϖM_coe, hpow_abv, zpow_neg, zpow_natCast,
        v.step_pow_e]
      change (pf.M : ℝ)⁻¹ = (p.val : ℝ)⁻¹
      rw [hpM]
    have hve_mul : v.e = (-n_val).toNat * (pf.M - 1) := by
      have hinj : n_val * ((pf.M - 1 : ℕ) : ℤ) = -(v.e : ℤ) :=
        StrictMono.injective (zpow_right_strictMono₀ v.one_lt_step) hstep_pow
      have htoNat : ((-n_val).toNat : ℤ) = -n_val := Int.toNat_of_nonneg (by omega)
      have hcast : ((v.e : ℕ) : ℤ) = (((-n_val).toNat * (pf.M - 1) : ℕ) : ℤ) := by
        push_cast; rw [htoNat]; linarith
      exact Int.ofNat.inj hcast
    have hkv_pos : 1 ≤ (-n_val).toNat := by omega
    have hcard_Iv : Fintype.card (inertiaSubgroup v) = v.e := by
      rw [← Nat.card_eq_fintype_card]; exact (inertia_ramification_facts v).1
    have hinj_I : Function.Injective (fun x : inertiaSubgroup v => (⟨eG x.1, hsub x.1 x.2⟩ : pl.inertia)) :=
      fun a b h => Subtype.ext (eG.injective (congrArg Subtype.val h))
    have hve_le : v.e ≤ pf.M - 1 := by
      rw [← hcard_Iv, ← hcard_pl]
      exact Fintype.card_le_of_injective _ hinj_I
    have hve_eq : v.e = pf.M - 1 := by
      have hge : pf.M - 1 ≤ v.e := by rw [hve_mul]; exact Nat.le_mul_of_pos_left _ hkv_pos
      omega
    have hnv_eq : n_val = -1 := by
      have hM1 : 0 < pf.M - 1 := by have := pf.hM_prime.two_le; omega
      have h1 : (-n_val).toNat = 1 := by nlinarith [hve_mul, hve_eq]
      omega
    have hϖM_unif : v.abv (ϖM : EM spec.base pf.M) = v.step⁻¹ := by
      rw [hstep_eq, hnv_eq, zpow_neg_one]
    have hbij_I : Function.Bijective (fun x : inertiaSubgroup v => (⟨eG x.1, hsub x.1 x.2⟩ : pl.inertia)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_I, by rw [hcard_Iv, hcard_pl, hve_eq]⟩
    have hI_iff : ∀ σ : Gal(EM spec.base pf.M / ℚ), σ ∈ v.asIdeal.inertia Gal(EM spec.base pf.M / ℚ) ↔ eG σ ∈ pl.inertia := by
      intro σ
      rw [ideal_inertia_eq_inertiaSubgroup]
      constructor
      · exact hsub σ
      · intro hmem
        obtain ⟨⟨τ, hτ⟩, hEq⟩ := hbij_I.2 ⟨eG σ, hmem⟩
        have : τ = σ := eG.injective (congrArg Subtype.val hEq)
        exact this ▸ hτ
    -- Frobenius coset match at `p = M`
    have hfrob_compat : ∃ ι ∈ pl.inertia, eG (frob v) = pl.frob * ι := by
      have h1 : (e0 (frob v)).1 = frob v₀ := by
        have hbot := Subgroup.mem_bot.mp (hI₀_bot ▸ hfst_frob)
        exact (inv_mul_eq_one.mp hbot).symm
      let f1 : Gal(spec.base.K₀ / ℚ) := pl.frob.1
      have hpl_frob1 : f1 = frob v₀ := by
        have h := congrArg Prod.fst hpl_frob
        change f1 = frob ((hpM ▸ placeIdxOf pf v : (baseFieldData spec.base).PlaceIdx pf.M).1) at h
        have hval : (hpM ▸ placeIdxOf pf v : (baseFieldData spec.base).PlaceIdx pf.M).1 = v₀ :=
          subst_subtype_val (P := fun q u => u ∈ pPlaces (spec.base.K₀) q) hpM (placeIdxOf pf v)
        rw [hval] at h
        exact h
      have hpl_frob2 : pl.frob.2 = 1 := congrArg Prod.snd hpl_frob
      let ι : pf.F_data.G := ((1 : (baseFieldData spec.base).G), (e0 (frob v)).2)
      refine ⟨ι, (hpl_I ι).mpr rfl, ?_⟩
      apply Prod.ext
      · change (e0 (frob v)).1 = f1 * 1
        rw [h1, hpl_frob1, mul_one]
      · change (e0 (frob v)).2 = pl.frob.2 * (e0 (frob v)).2
        rw [hpl_frob2, one_mul]
    -- Contact weight match at `p = M`
    have hcw_compat : ∀ σ : Gal(EM spec.base pf.M / ℚ),
        σ ∈ v.asIdeal.inertia Gal(EM spec.base pf.M / ℚ) → σ ≠ 1 →
        -Real.log (v.abv ((ϖM : EM spec.base pf.M) - σ (ϖM : EM spec.base pf.M))) = pl.contactWeight (eG σ) := by
      intro σ hσ hne1
      rw [ideal_inertia_eq_inertiaSubgroup] at hσ
      have h1 : (e0 σ).1 = 1 := Subgroup.mem_bot.mp (hI₀_bot ▸ hfst_inertia σ hσ)
      have h2_ne : (e0 σ).2 ≠ 1 := by
        intro h2
        apply hne1
        apply e0.injective
        rw [map_one]
        exact Prod.ext h1 h2
      have hspec := IsPrimitiveRoot.autToPow_spec ℚ hζ σ
      set u : ℕ := ((e0 σ).2 : ZMod pf.M).val
      have hu_lt : u < pf.M := ZMod.val_lt _
      have hu_cast : (u : ZMod pf.M) = ((e0 σ).2 : ZMod pf.M) := ZMod.natCast_zmod_val _
      have hu_ne0 : u ≠ 0 := by
        intro h0
        have hz0 : ((e0 σ).2 : ZMod pf.M) = 0 := by rw [← hu_cast, h0, Nat.cast_zero]
        exact Units.ne_zero (e0 σ).2 hz0
      have hu_ne1 : u ≠ 1 := by
        intro h1u
        apply h2_ne
        apply Units.ext
        rw [← hu_cast, h1u, Nat.cast_one, Units.val_one]
      have hu1_mem : u - 1 ∈ Finset.Ico 1 pf.M := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hσζ : σ (zetaEM spec.base pf.M) = zetaEM spec.base pf.M ^ u := hspec.symm
      have hdiff : (ϖM : EM spec.base pf.M) - σ (ϖM : EM spec.base pf.M) =
          -(zetaEM spec.base pf.M * (1 - zetaEM spec.base pf.M ^ (u - 1))) := by
        change (1 - zetaEM spec.base pf.M) - σ (1 - zetaEM spec.base pf.M) = _
        rw [map_sub, map_one, hσζ]
        have hpow_u : zetaEM spec.base pf.M ^ u = zetaEM spec.base pf.M * zetaEM spec.base pf.M ^ (u - 1) := by
          conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
        rw [hpow_u]; ring
      have habv_diff : v.abv ((ϖM : EM spec.base pf.M) - σ (ϖM : EM spec.base pf.M)) =
          v.abv (1 - zetaEM spec.base pf.M) := by
        rw [hdiff, map_neg_eq_map, map_mul, hζ_abv1, one_mul, hζ_abv.1 (u - 1) hu1_mem]
      rw [habv_diff]
      have hcw_eq : pl.contactWeight (eG σ) = Real.log (pf.M : ℝ) / ((pf.M : ℝ) - 1) := by
        have h := hpl_cw (eG σ)
        change pl.contactWeight (eG σ) =
          if (e0 σ).1 = 1 ∧ (e0 σ).2 ≠ 1 then Real.log (pf.M : ℝ) / ((pf.M : ℝ) - 1) else 0 at h
        rw [h, ite_eq_left ⟨h1, h2_ne⟩]
      rw [hcw_eq]
      have hlog_pow := congrArg Real.log hpow_abv
      rw [Real.log_pow, Real.log_inv] at hlog_pow
      have hM1_cast : ((pf.M - 1 : ℕ) : ℝ) = (pf.M : ℝ) - 1 := by
        rw [Nat.cast_sub pf.hM_prime.one_lt.le, Nat.cast_one]
      have hM1_ne : (pf.M : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (pf.M : ℝ) := by exact_mod_cast pf.hM_prime.two_le
        linarith
      rw [hM1_cast] at hlog_pow
      exact (eq_div_iff hM1_ne).mpr (by linarith)
    exact ⟨hI_iff, by rw [hve_eq, hcard_pl], hfrob_compat, ⟨ϖM, hϖM_unif, hcw_compat⟩⟩
  · -- **Case 2: `p.val ≠ pf.M` (unramified in `EM k M / spec.base.K₀`)**
    obtain ⟨hpl_I, hcard_pl0, hpl_frob1, hpl_frob2, hpl_cw⟩ := adjoinCyclotomic_place_ne_M_fields
      (baseFieldData spec.base) pf.hM_prime pf.hM_odd pf.hM_unram p.property hpM (placeIdxOf pf v)
    -- Since `p.val ≠ pf.M`, `v.abv (M : E) = 1`, hence `v.abv (1 - ζ_M ^ a) = 1` for all `a ∈ [1, M)`.
    have hndvd : ¬ p.val ∣ pf.M := by
      intro hdvd
      rcases pf.hM_prime.eq_one_or_self_of_dvd p.val hdvd with h1 | hEq
      · exact p.property.ne_one h1
      · exact hpM hEq
    have hM_abv1 : v.abv (pf.M : EM spec.base pf.M) = 1 := abv_natCast_eq_one_of_not_dvd v hndvd
    have h1sub_eq1 : ∀ a ∈ Finset.Ico 1 pf.M, v.abv ((1 : EM spec.base pf.M) - zetaEM spec.base pf.M ^ a) = 1 := by
      have hpow1 : v.abv ((1 : EM spec.base pf.M) - zetaEM spec.base pf.M) ^ (pf.M - 1) = 1 :=
        hζ_abv.2.trans hM_abv1
      have hM1_ne : pf.M - 1 ≠ 0 := by have := pf.hM_prime.two_le; omega
      have hbase1 : v.abv ((1 : EM spec.base pf.M) - zetaEM spec.base pf.M) = 1 := by
        have hle := (FinPlace.isIntegral_iff _).mp
          ((isIntegral_one (R := ℤ)).sub (isIntegral_zetaEM spec.base pf.hM_prime.ne_zero)) v
        by_contra hne
        exact (pow_lt_one₀ (v.abv.nonneg _) (lt_of_le_of_ne hle hne) hM1_ne).ne hpow1
      intro a ha
      rw [hζ_abv.1 a ha, hbase1]
    -- Helper: if `v.abv (ζ^a - ζ^b) < 1`, then `(a : ZMod M) = (b : ZMod M)`.
    have hζ_mod_eq : ∀ a b : ℕ, v.abv (zetaEM spec.base pf.M ^ a - zetaEM spec.base pf.M ^ b) < 1 →
        (a : ZMod pf.M) = (b : ZMod pf.M) := by
      intro a b hlt
      by_contra hne
      let d : ℕ := ((a : ZMod pf.M) - (b : ZMod pf.M)).val
      have hd_cast : (d : ZMod pf.M) = (a : ZMod pf.M) - (b : ZMod pf.M) := ZMod.natCast_zmod_val _
      have hd_ne0 : d ≠ 0 := by
        intro h0
        have : (a : ZMod pf.M) - (b : ZMod pf.M) = 0 := by rw [← hd_cast, h0, Nat.cast_zero]
        exact hne (sub_eq_zero.mp this)
      have hd_mem : d ∈ Finset.Ico 1 pf.M := Finset.mem_Ico.mpr ⟨by omega, ZMod.val_lt _⟩
      have hmod : a ≡ b + d [MOD pf.M] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast [d]; rw [ZMod.natCast_zmod_val]; ring
      have hpow_eq : zetaEM spec.base pf.M ^ a = zetaEM spec.base pf.M ^ b * zetaEM spec.base pf.M ^ d := by
        rw [← pow_add]
        exact pow_eq_pow_of_modEq hζ.pow_eq_one hmod
      have habv_eq : v.abv (zetaEM spec.base pf.M ^ a - zetaEM spec.base pf.M ^ b) = 1 := by
        rw [hpow_eq, show zetaEM spec.base pf.M ^ b * zetaEM spec.base pf.M ^ d - zetaEM spec.base pf.M ^ b =
          -(zetaEM spec.base pf.M ^ b * (1 - zetaEM spec.base pf.M ^ d)) by ring,
          map_neg_eq_map, map_mul, map_pow, hζ_abv1, one_pow, one_mul, h1sub_eq1 d hd_mem]
      linarith
    -- Every `σ ∈ inertiaSubgroup v` has `(e0 σ).2 = 1` and `(e0 σ).1 ∈ inertiaSubgroup v₀`.
    have hsub : ∀ σ ∈ inertiaSubgroup v, eG σ ∈ pl.inertia := by
      intro σ hσ
      have hspec := IsPrimitiveRoot.autToPow_spec ℚ hζ σ
      let ζO : 𝓞 (EM spec.base pf.M) := ⟨zetaEM spec.base pf.M, isIntegral_zetaEM spec.base pf.hM_prime.ne_zero⟩
      have hlt : v.abv (zetaEM spec.base pf.M ^ ((e0 σ).2 : ZMod pf.M).val - zetaEM spec.base pf.M ^ 1) < 1 := by
        change v.abv (zetaEM spec.base pf.M ^ ((IsPrimitiveRoot.autToPow ℚ hζ σ : (ZMod pf.M)ˣ) : ZMod pf.M).val -
          zetaEM spec.base pf.M ^ 1) < 1
        rw [pow_one, hspec]; exact hσ ζO
      have h2z : (((e0 σ).2 : ZMod pf.M).val : ZMod pf.M) = (1 : ZMod pf.M) := by
        simpa using hζ_mod_eq _ 1 hlt
      rw [ZMod.natCast_zmod_val] at h2z
      have h2 : (e0 σ).2 = 1 := Units.ext h2z
      exact (hpl_I (eG σ)).mpr ⟨hfst_inertia σ hσ, h2⟩
    -- Compare cardinalities: `v₀.e ≤ v.e = |I_v| ≤ |pl.inertia| = |I_{v₀}| = v₀.e`.
    have hcard_pl : Fintype.card pl.inertia = v₀.e := by
      have h1 : Fintype.card pl.inertia = Fintype.card (inertiaSubgroup v₀) := hcard_pl0
      rw [h1, ← Nat.card_eq_fintype_card]
      exact (inertia_ramification_facts v₀).1
    have hcard_Iv : Fintype.card (inertiaSubgroup v) = v.e := by
      rw [← Nat.card_eq_fintype_card]; exact (inertia_ramification_facts v).1
    have hinj_I : Function.Injective (fun x : inertiaSubgroup v => (⟨eG x.1, hsub x.1 x.2⟩ : pl.inertia)) :=
      fun a b h => Subtype.ext (eG.injective (congrArg Subtype.val h))
    have hve_le : v.e ≤ v₀.e := by
      rw [← hcard_Iv, ← hcard_pl]
      exact Fintype.card_le_of_injective _ hinj_I
    have hve_ge : v₀.e ≤ v.e := by
      have heq := FinPlace.e_eq (i := embK₀ToEM spec.base pf.M) (w := v) (v := v₀) rfl
      rw [heq]
      exact Nat.le_mul_of_pos_right v₀.e (v.relE_pos (embK₀ToEM spec.base pf.M))
    have hve_eq : v.e = v₀.e := le_antisymm hve_le hve_ge
    have hbij_I : Function.Bijective (fun x : inertiaSubgroup v => (⟨eG x.1, hsub x.1 x.2⟩ : pl.inertia)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_I, by rw [hcard_Iv, hcard_pl, hve_eq]⟩
    have hI_iff : ∀ σ : Gal(EM spec.base pf.M / ℚ), σ ∈ v.asIdeal.inertia Gal(EM spec.base pf.M / ℚ) ↔ eG σ ∈ pl.inertia := by
      intro σ
      rw [ideal_inertia_eq_inertiaSubgroup]
      constructor
      · exact hsub σ
      · intro hmem
        obtain ⟨⟨τ, hτ⟩, hEq⟩ := hbij_I.2 ⟨eG σ, hmem⟩
        have : τ = σ := eG.injective (congrArg Subtype.val hEq)
        exact this ▸ hτ
    -- Frobenius coset match at `p ≠ M`
    have hfrob_compat : ∃ ι ∈ pl.inertia, eG (frob v) = pl.frob * ι := by
      let ζO : 𝓞 (EM spec.base pf.M) := ⟨zetaEM spec.base pf.M, isIntegral_zetaEM spec.base pf.hM_prime.ne_zero⟩
      have hspec := IsPrimitiveRoot.autToPow_spec ℚ hζ (frob v)
      have hlt : v.abv (zetaEM spec.base pf.M ^ ((e0 (frob v)).2 : ZMod pf.M).val - zetaEM spec.base pf.M ^ p.val) < 1 := by
        change v.abv (zetaEM spec.base pf.M ^ ((IsPrimitiveRoot.autToPow ℚ hζ (frob v) : (ZMod pf.M)ˣ) : ZMod pf.M).val -
          zetaEM spec.base pf.M ^ p.val) < 1
        rw [hspec]; exact frob_spec v ζO
      have h2z : (((e0 (frob v)).2 : ZMod pf.M).val : ZMod pf.M) = (p.val : ZMod pf.M) :=
        hζ_mod_eq _ p.val hlt
      rw [ZMod.natCast_zmod_val] at h2z
      let f1 : Gal(spec.base.K₀ / ℚ) := pl.frob.1
      have h1 : f1 = frob v₀ := hpl_frob1
      let ι : pf.F_data.G := (((frob v₀)⁻¹ * (e0 (frob v)).1 : (baseFieldData spec.base).G), (1 : (ZMod pf.M)ˣ))
      refine ⟨ι, (hpl_I ι).mpr ⟨hfst_frob, rfl⟩, ?_⟩
      apply Prod.ext
      · change (e0 (frob v)).1 = f1 * ((frob v₀)⁻¹ * (e0 (frob v)).1)
        rw [h1]; group
      · apply Units.ext
        change ((e0 (frob v)).2 : ZMod pf.M) = (pl.frob.2 : ZMod pf.M) * 1
        rw [hpl_frob2, mul_one, h2z]
    -- Uniformizer pulled back from `v₀`: `ϖE = embE0ToEM (uniformizer v₀)`
    let ϖE : 𝓞 (EM spec.base pf.M) := RingOfIntegers.mapRingHom (embK₀ToEM spec.base pf.M) (uniformizer v₀)
    have hstep_eq : v.step = v₀.step := by
      have hpow : v.step ^ v.e = v₀.step ^ v.e := by
        rw [v.step_pow_e, hve_eq, v₀.step_pow_e, hv₀_p]
      exact (pow_left_inj₀ v.step_pos.le v₀.step_pos.le v.e_pos.ne').mp hpow
    have hϖE_unif : v.abv (ϖE : EM spec.base pf.M) = v.step⁻¹ := by
      have h1 : v.abv (ϖE : EM spec.base pf.M) = v₀.abv (uniformizer v₀ : spec.base.K₀) :=
        (FinPlace.abv_comap (embK₀ToEM spec.base pf.M) v _).symm
      rw [h1, abv_uniformizer v₀, zpow_neg_one, hstep_eq]
    have hcw_compat : ∀ σ : Gal(EM spec.base pf.M / ℚ),
        σ ∈ v.asIdeal.inertia Gal(EM spec.base pf.M / ℚ) → σ ≠ 1 →
        -Real.log (v.abv ((ϖE : EM spec.base pf.M) - σ (ϖE : EM spec.base pf.M))) = pl.contactWeight (eG σ) := by
      intro σ hσ hne1
      rw [ideal_inertia_eq_inertiaSubgroup] at hσ
      have hmem := (hpl_I (eG σ)).mp (hsub σ hσ)
      have h1_mem : (e0 σ).1 ∈ inertiaSubgroup v₀ := hmem.1
      have h2 : (e0 σ).2 = 1 := hmem.2
      have h1_ne : (e0 σ).1 ≠ 1 := by
        intro h1
        apply hne1
        apply e0.injective
        rw [map_one]
        exact Prod.ext h1 h2
      have hcw_eq : pl.contactWeight (eG σ) = placeContactWeight v₀ (e0 σ).1 := by
        have h := hpl_cw (eG σ)
        change pl.contactWeight (eG σ) = if (e0 σ).2 = 1 then placeContactWeight v₀ (e0 σ).1 else 0 at h
        rw [h, ite_eq_left h2]
      rw [hcw_eq]
      unfold placeContactWeight
      rw [ite_eq_left ⟨h1_mem, h1_ne⟩]
      congr 2
      symm
      rw [FinPlace.abv_comap, map_sub, galEMEquiv_fst_apply spec.base pf.hM_prime h_unram]
      rfl
    exact ⟨hI_iff, by rw [hve_eq, hcard_pl], hfrob_compat, ⟨ϖE, hϖE_unif, hcw_compat⟩⟩

/-- Exact Frobenius-coset compatibility under `galEMEquivF` for EVERY shift difference `d : ℕ`. -/
theorem galEMEquivF_frob_coset_iff (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M))
    (d : ℕ) (g₁ g₂ : Gal(EM spec.base pf.M / ℚ)) :
    let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
    let pl := pf.F_data.place v.resPrime.val (placeIdxOf pf v)
    (∃ σ ∈ v.asIdeal.inertia Gal(EM spec.base pf.M / ℚ), g₂ = (frob v) ^ d * σ * g₁) ↔
      (∃ σ' ∈ pl.inertia, eG g₂ = pl.frob ^ d * σ' * eG g₁) := by
  intro eG pl
  obtain ⟨hI_iff, _, ⟨ι₀, hι₀, hfrob_eq⟩, _⟩ := galEMEquivF_place_compat pf v
  change eG (frob v) = pl.frob * ι₀ at hfrob_eq
  change ι₀ ∈ pl.inertia at hι₀
  -- `eG (frob v)` normalizes `pl.inertia` (since `frob v` normalizes `inertiaSubgroup v`),
  -- hence `pl.frob = eG (frob v) * ι₀⁻¹` also normalizes `pl.inertia`.
  have hnorm_eG : ∀ x ∈ pl.inertia, eG (frob v) * x * (eG (frob v))⁻¹ ∈ pl.inertia := by
    intro x hx
    have hpre : eG.symm x ∈ v.asIdeal.inertia Gal(EM spec.base pf.M / ℚ) := by
      rw [hI_iff, MulEquiv.apply_symm_apply]; exact hx
    rw [ideal_inertia_eq_inertiaSubgroup] at hpre
    have hconj := conj_mem_inertiaSubgroup (frob_mem_decompSubgroup v) hpre
    rw [← ideal_inertia_eq_inertiaSubgroup, hI_iff, map_mul, map_mul, map_inv,
      MulEquiv.apply_symm_apply] at hconj
    exact hconj
  have hnorm_pl : ∀ x ∈ pl.inertia, pl.frob * x * pl.frob⁻¹ ∈ pl.inertia := by
    intro x hx
    have hpl_eq : pl.frob = eG (frob v) * ι₀⁻¹ := by rw [hfrob_eq, mul_inv_cancel_right]
    rw [hpl_eq, mul_inv_rev, inv_inv]
    have h1 : ι₀⁻¹ * x * ι₀ ∈ pl.inertia :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hι₀) hx) hι₀
    have h2 := hnorm_eG _ h1
    simpa [mul_assoc] using h2
  -- `(frob v)⁻¹` also lies in `decompSubgroup v`, so `(eG (frob v))⁻¹` and `pl.frob⁻¹` also normalize `pl.inertia`.
  have hnorm_eG_inv : ∀ x ∈ pl.inertia, (eG (frob v))⁻¹ * x * eG (frob v) ∈ pl.inertia := by
    intro x hx
    have hpre : eG.symm x ∈ v.asIdeal.inertia Gal(EM spec.base pf.M / ℚ) := by
      rw [hI_iff, MulEquiv.apply_symm_apply]; exact hx
    rw [ideal_inertia_eq_inertiaSubgroup] at hpre
    have hconj := conj_mem_inertiaSubgroup (Subgroup.inv_mem _ (frob_mem_decompSubgroup v)) hpre
    rw [inv_inv, ← ideal_inertia_eq_inertiaSubgroup, hI_iff, map_mul, map_mul, map_inv,
      MulEquiv.apply_symm_apply] at hconj
    exact hconj
  have hnorm_pl_inv : ∀ x ∈ pl.inertia, pl.frob⁻¹ * x * pl.frob ∈ pl.inertia := by
    intro x hx
    have hpl_eq : pl.frob = eG (frob v) * ι₀⁻¹ := by rw [hfrob_eq, mul_inv_cancel_right]
    rw [hpl_eq, mul_inv_rev, inv_inv]
    have h1 := hnorm_eG_inv x hx
    have h2 : ι₀ * ((eG (frob v))⁻¹ * x * eG (frob v)) * ι₀⁻¹ ∈ pl.inertia :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ hι₀ h1) (Subgroup.inv_mem _ hι₀)
    simpa [mul_assoc] using h2
  have hpow_coset : ∀ m : ℕ, ∃ ι ∈ pl.inertia, eG (frob v) ^ m = pl.frob ^ m * ι := by
    intro m
    induction m with
    | zero => exact ⟨1, Subgroup.one_mem _, by simp⟩
    | succ m ih =>
      obtain ⟨ι, hι, hEq⟩ := ih
      refine ⟨(pl.frob⁻¹ * ι * pl.frob) * ι₀,
        Subgroup.mul_mem _ (hnorm_pl_inv ι hι) hι₀, ?_⟩
      rw [pow_succ, pow_succ, hEq, hfrob_eq]
      group
  obtain ⟨ι_d, hι_d, hpow_eq⟩ := hpow_coset d
  constructor
  · rintro ⟨σ, hσ, hEq⟩
    refine ⟨ι_d * eG σ, Subgroup.mul_mem _ hι_d ((hI_iff σ).mp hσ), ?_⟩
    have := congrArg eG hEq
    rw [map_mul, map_mul, map_pow, hpow_eq] at this
    simpa [mul_assoc] using this
  · rintro ⟨σ', hσ', hEq⟩
    let τ : pf.F_data.G := ι_d⁻¹ * σ'
    have hτ : τ ∈ pl.inertia := Subgroup.mul_mem _ (Subgroup.inv_mem _ hι_d) hσ'
    refine ⟨eG.symm τ, (hI_iff (eG.symm τ)).mpr (by rwa [MulEquiv.apply_symm_apply]), ?_⟩
    apply eG.injective
    rw [map_mul, map_mul, map_pow, hpow_eq, MulEquiv.apply_symm_apply, hEq]
    dsimp only [τ]
    group

/-- **Direct `slotContact` formula in terms of `pf.F_data.place`** at every `v : FinPlace (EM spec.base pf.M)`. -/
theorem slotContact_eq_F_data (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M))
    (s₁ s₂ : ℕ) (g₁ g₂ : Gal(EM spec.base pf.M / ℚ)) :
    let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
    let p := v.resPrime
    let pl := pf.F_data.place p.val (placeIdxOf pf v)
    slotContact (p := p) (K := EM spec.base pf.M) (s₁, Jets.emb v g₁⁻¹) (s₂, Jets.emb v g₂⁻¹) =
      if s₁ = s₂ then
        ((p.val : ℝ) ^ s₁)⁻¹ * pl.contactWeight (eG g₂ * (eG g₁)⁻¹)
      else if s₁ < s₂ then
        if ∃ σ ∈ pl.inertia, eG g₂ = pl.frob ^ (s₂ - s₁) * σ * eG g₁ then
          ((p.val : ℝ) ^ s₂)⁻¹ * (Real.log p.val / (Fintype.card pl.inertia : ℝ))
        else 0
      else
        if ∃ σ ∈ pl.inertia, eG g₁ = pl.frob ^ (s₁ - s₂) * σ * eG g₂ then
          ((p.val : ℝ) ^ s₁)⁻¹ * (Real.log p.val / (Fintype.card pl.inertia : ℝ))
        else 0 := by
  intro eG p pl
  obtain ⟨hI_iff, hve_eq, _, ⟨ϖ, hϖ, hcw⟩⟩ := galEMEquivF_place_compat pf v
  rw [slotContact_eq_inertia_frob v s₁ s₂ g₁ g₂ ϖ hϖ]
  by_cases hs : s₁ = s₂
  · rw [ite_eq_left hs, ite_eq_left hs]
    by_cases hg : g₂ = g₁
    · rw [ite_eq_left hg, hg, mul_inv_cancel, pl.contactWeight_outside 1 (Or.inr rfl), mul_zero]
    · rw [ite_eq_right hg]
      have hne1 : g₂ * g₁⁻¹ ≠ 1 := fun h => hg (mul_inv_eq_one.mp h)
      by_cases hmem : g₂ * g₁⁻¹ ∈ v.asIdeal.inertia Gal(EM spec.base pf.M / ℚ)
      · rw [ite_eq_left hmem, hcw _ hmem hne1, map_mul, map_inv]
      · rw [ite_eq_right hmem]
        have hnotF : eG g₂ * (eG g₁)⁻¹ ∉ pl.inertia := by
          rw [← map_inv, ← map_mul, ← hI_iff]; exact hmem
        rw [pl.contactWeight_outside _ (Or.inl hnotF), mul_zero]
  · rw [ite_eq_right hs, ite_eq_right hs]
    by_cases hlt : s₁ < s₂
    · rw [ite_eq_left hlt, ite_eq_left hlt, hve_eq]
      exact if_congr (galEMEquivF_frob_coset_iff pf v (s₂ - s₁) g₁ g₂) rfl rfl
    · rw [ite_eq_right hlt, ite_eq_right hlt, hve_eq]
      exact if_congr (galEMEquivF_frob_coset_iff pf v (s₁ - s₂) g₂ g₁) rfl rfl

/-! ### 2.2 Period-Folded Local Requests, Local Contact Identity, and Global Contact Identity (`C_slot`) -/

/-- Period-folded rank-1 local request on `Fin (S_max + 1) × Gal(EM k M / ℚ)` attached to a
natural-number profile table `fNat : ι → Gal(EM k M / ℚ) → ℕ` and period refinement `pieceAt`. -/
def reqOfProfile {ι : Type} {pf : PresentedFrame spec} (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option ι)
    (fNat : ι → Gal(EM spec.base pf.M / ℚ) → ℕ) (m : Fin K_p) :
    LocalReq v.resPrime (EM spec.base pf.M) (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) 1 where
  slot := fun sg => (sg.1.val, Jets.emb v sg.2⁻¹)
  row := fun _ _ => 1
  order := fun sg => (pieceAt m sg.1).elim 0 (fun i => fNat i sg.2)

/-- The slot map `(s, g) ↦ (s.val, Jets.emb v g⁻¹)` is injective. -/
lemma slot_reqOfProfile_injective {K : Type} [Field K] [NumberField K]
    (v : FinPlace K) (S_max : ℕ) :
    Function.Injective (fun sg : Fin (S_max + 1) × Gal(K/ℚ) =>
      ((sg.1.val, Jets.emb v sg.2⁻¹) : AlignedSlot v.resPrime K)) := by
  intro ⟨s₁, g₁⟩ ⟨s₂, g₂⟩ h
  have hs : s₁ = s₂ := Fin.ext (congrArg Prod.fst h)
  have he : Jets.emb v g₁⁻¹ = Jets.emb v g₂⁻¹ := congrArg Prod.snd h
  have hg : g₁ = g₂ := by
    ext x
    have hx := RingHom.congr_fun he x
    change (algebraMap (PadicAlgCl v.resPrime) ℂ_[v.resPrime]) (v.embedding ((g₁⁻¹)⁻¹ x)) =
      (algebraMap (PadicAlgCl v.resPrime) ℂ_[v.resPrime]) (v.embedding ((g₂⁻¹)⁻¹ x)) at hx
    rw [inv_inv, inv_inv] at hx
    exact v.embedding.injective ((algebraMap (PadicAlgCl v.resPrime) ℂ_[v.resPrime]).injective hx)
  exact Prod.ext hs hg

/-- Polymorphic helper: any rank-1 `LocalReq` with constant row `1` and injective slot map is
independent (`LocalReq.Indep`). -/
private lemma localReq_indep_of_row_one_inj {p : Nat.Primes} {K : Type} [Field K]
    [NumberField K] [IsGalois ℚ K] {α : Type*} [Fintype α]
    (req : LocalReq p K α 1) (hrow : ∀ a, req.row a 0 = 1) (hinj : Function.Injective req.slot) :
    req.Indep := by
  intro a _
  refine ⟨fun _ => 1, ?_, fun b hba hslot _ => absurd (hinj hslot) hba⟩
  change evOC (p := p) (K := K) (req.slot a).1 (req.slot a).2
    (∑ j : Fin 1, req.row a j * (1 : SCoef p K)) ≠ 0
  rw [Fin.sum_univ_one, hrow a, one_mul, map_one]
  exact one_ne_zero

/-- `reqOfProfile` is ALWAYS independent (`LocalReq.Indep`). -/
theorem reqOfProfile_indep {ι : Type} {pf : PresentedFrame spec}
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option ι)
    (fNat : ι → Gal(EM spec.base pf.M / ℚ) → ℕ) (m : Fin K_p) :
    (reqOfProfile (pf := pf) v pieceAt fNat m).Indep :=
  localReq_indep_of_row_one_inj _ (fun _ => rfl) (slot_reqOfProfile_injective v S_max)

/-- Order-independent symmetric form of `pairContactSum` whenever `slotContact` vanishes on equal
indices. -/
private lemma pairContactSum_eq_half_sum {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] {α : Type*} [Fintype α] [LinearOrder α]
    (τ : α → AlignedSlot p K) (q : α → ℝ)
    (hdiag : ∀ a : α, slotContact (p := p) (K := K) (τ a) (τ a) = 0) :
    pairContactSum (p := p) (K := K) τ q =
      (1 / 2 : ℝ) * ∑ a : α, ∑ b : α, q a * q b * slotContact (p := p) (K := K) (τ a) (τ b) := by
  let F : α → α → ℝ := fun a b => q a * q b * slotContact (p := p) (K := K) (τ a) (τ b)
  have hsym : ∀ a b, F a b = F b a := fun a b => by
    dsimp only [F]; rw [slotContact_symm]; ring
  have hdiagF : ∀ a, F a a = 0 := fun a => by dsimp only [F]; rw [hdiag a, mul_zero]
  have hsplit : (∑ a : α, ∑ b : α, F a b) =
      (∑ a : α, ∑ b : α, if b < a then F a b else 0) +
      (∑ a : α, ∑ b : α, if a < b then F a b else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy b a with hlt | hab | hgt
    · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), add_zero]
    · subst hab
      rw [hdiagF b, ite_eq_right (lt_irrefl b), add_zero]
    · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, zero_add]
  have hswap : (∑ a : α, ∑ b : α, if a < b then F a b else 0) =
      ∑ a : α, ∑ b : α, if b < a then F a b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp [hsym]
  have hpcs : pairContactSum (p := p) (K := K) τ q =
      ∑ a : α, ∑ b : α, if b < a then F a b else 0 := by
    unfold pairContactSum
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · dsimp only [F]; rw [slotContact_symm]
    · rfl
  change pairContactSum (p := p) (K := K) τ q = (1 / 2 : ℝ) * ∑ a : α, ∑ b : α, F a b
  rw [hpcs, hsplit, hswap]
  ring

/-- Helper: correlation integral `K_corr` of two real step functions supported on a period-refined
`SlotPartition`, evaluated as a finite sum over period pieces `D_k m` and shifts `s`. -/
private lemma K_corr_period_folded {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Nat.Primes) (part : SlotPartition ι)
    {u_min u_max : ℝ} (_hu_min : 0 < u_min)
    (hbounds : ∀ i : ι, u_min ≤ (part.piece i).lo ∧ (part.piece i).hi ≤ u_max)
    (D₀ : Band) (hD₀ : Period p D₀) (hD₀_le : D₀.hi ≤ u_min)
    {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option ι)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ m : Fin K_p, (D_k m : Set ℝ)) = (D₀ : Set ℝ))
    (hgt_Smax : ∀ (m : Fin K_p) (s : ℕ), S_max < s →
      ∀ u ∈ (D_k m : Set ℝ), ∀ i : ι, (p.val : ℝ) ^ s * u ∉ (part.piece i : Set ℝ))
    (hpieceAt : ∀ (m : Fin K_p) (s : Fin (S_max + 1)),
      match pieceAt m s with
      | some i => ∀ u ∈ (D_k m : Set ℝ), (p.val : ℝ) ^ s.val * u ∈ (part.piece i : Set ℝ)
      | none => ∀ u ∈ (D_k m : Set ℝ), ∀ i : ι, (p.val : ℝ) ^ s.val * u ∉ (part.piece i : Set ℝ))
    (f₁ f₂ : ℝ → ℝ) (v₁ v₂ : ι → ℝ)
    (hf₁_on : ∀ i, ∀ u ∈ (part.piece i : Set ℝ), f₁ u = v₁ i)
    (hf₁_out : ∀ u, (∀ i, u ∉ (part.piece i : Set ℝ)) → f₁ u = 0)
    (hf₂_on : ∀ i, ∀ u ∈ (part.piece i : Set ℝ), f₂ u = v₂ i)
    (hf₂_out : ∀ u, (∀ i, u ∉ (part.piece i : Set ℝ)) → f₂ u = 0)
    (d : ℕ) :
    (K_corr (fun u => (f₁ u : ℂ)) (fun u => (f₂ u : ℂ)) ((p.val : ℝ) ^ d)).re =
      ∑ m : Fin K_p, (D_k m).width *
        ∑ s₂ : Fin (S_max + 1),
          if hd : d ≤ s₂.val then
            ((p.val : ℝ) ^ s₂.val)⁻¹ *
              ((pieceAt m ⟨s₂.val - d, by omega⟩).elim 0 v₁ * (pieceAt m s₂).elim 0 v₂)
          else 0 := by
  have hp_gt1 : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := zero_lt_one.trans hp_gt1
  -- Rewrite `(K_corr f₁ f₂ (p^d)).re` as real Lebesgue integral over `Ioi 0`.
  have hre : (K_corr (fun u => (f₁ u : ℂ)) (fun u => (f₂ u : ℂ)) ((p.val : ℝ) ^ d)).re =
      ∫ y in Set.Ioi (0 : ℝ), f₁ (y / (p.val : ℝ) ^ d) * f₂ y / y ^ 2 := by
    unfold K_corr
    have hfun : (fun u : ℝ => (f₁ (u / (p.val : ℝ) ^ d) : ℂ) * star (f₂ u : ℂ) / (u : ℂ) ^ 2) =
        fun u : ℝ => ((f₁ (u / (p.val : ℝ) ^ d) * f₂ u / u ^ 2 : ℝ) : ℂ) := by
      ext u; simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; rfl
    rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
  rw [hre]
  -- Pairwise disjointness of the scaled bands `B(m, s) = (D_k m).scale (p^s)`.
  let B : Fin K_p × Fin (S_max + 1) → Band :=
    fun ms => (D_k ms.1).scale ((p.val : ℝ) ^ ms.2.val) (pow_pos hp_pos ms.2.val)
  have hB_disj : Pairwise fun ms₁ ms₂ : Fin K_p × Fin (S_max + 1) =>
      Disjoint (B ms₁ : Set ℝ) (B ms₂ : Set ℝ) := by
    intro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ hne
    rw [Set.disjoint_left]
    intro y h1 h2
    have hps1 : 0 < (p.val : ℝ) ^ s₁.val := pow_pos hp_pos s₁.val
    have hps2 : 0 < (p.val : ℝ) ^ s₂.val := pow_pos hp_pos s₂.val
    rw [Band.coe_eq, Set.mem_Ico, Band.lo_scale, Band.hi_scale] at h1 h2
    have hD1 : y / (p.val : ℝ) ^ s₁.val ∈ (D_k m₁ : Set ℝ) := by
      rw [Band.coe_eq, Set.mem_Ico]
      exact ⟨(le_div_iff₀ hps1).mpr (by linarith [h1.1]), (div_lt_iff₀ hps1).mpr (by linarith [h1.2])⟩
    have hD2 : y / (p.val : ℝ) ^ s₂.val ∈ (D_k m₂ : Set ℝ) := by
      rw [Band.coe_eq, Set.mem_Ico]
      exact ⟨(le_div_iff₀ hps2).mpr (by linarith [h2.1]), (div_lt_iff₀ hps2).mpr (by linarith [h2.2])⟩
    by_cases hs : s₁ = s₂
    · subst hs
      exact Set.disjoint_left.mp (hD_disj fun hm => hne (Prod.ext hm rfl)) hD1 hD2
    · have hD1_0 : y / (p.val : ℝ) ^ s₁.val ∈ (D₀ : Set ℝ) := hD_union ▸ Set.mem_iUnion.mpr ⟨m₁, hD1⟩
      have hD2_0 : y / (p.val : ℝ) ^ s₂.val ∈ (D₀ : Set ℝ) := hD_union ▸ Set.mem_iUnion.mpr ⟨m₂, hD2⟩
      rw [Band.coe_eq, Set.mem_Ico] at hD1_0 hD2_0
      have hper : D₀.hi = (p.val : ℝ) * D₀.lo := hD₀
      have hy1_lo : (p.val : ℝ) ^ s₁.val * D₀.lo ≤ y := by
        rw [mul_comm]; exact (le_div_iff₀ hps1).mp hD1_0.1
      have hy1_hi : y < (p.val : ℝ) ^ (s₁.val + 1) * D₀.lo := by
        have : y < (p.val : ℝ) ^ s₁.val * D₀.hi := by
          rw [mul_comm]; exact (div_lt_iff₀ hps1).mp hD1_0.2
        rw [hper, ← mul_assoc, ← pow_succ] at this; exact this
      have hy2_lo : (p.val : ℝ) ^ s₂.val * D₀.lo ≤ y := by
        rw [mul_comm]; exact (le_div_iff₀ hps2).mp hD2_0.1
      have hy2_hi : y < (p.val : ℝ) ^ (s₂.val + 1) * D₀.lo := by
        have : y < (p.val : ℝ) ^ s₂.val * D₀.hi := by
          rw [mul_comm]; exact (div_lt_iff₀ hps2).mp hD2_0.2
        rw [hper, ← mul_assoc, ← pow_succ] at this; exact this
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hs) with hlt | hgt
      · have : (p.val : ℝ) ^ (s₁.val + 1) * D₀.lo ≤ (p.val : ℝ) ^ s₂.val * D₀.lo :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp_gt1.le hlt) D₀.pos.le
        linarith
      · have : (p.val : ℝ) ^ (s₂.val + 1) * D₀.lo ≤ (p.val : ℝ) ^ s₁.val * D₀.lo :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp_gt1.le hgt) D₀.pos.le
        linarith
  -- Every `y ∈ Ioi 0` outside `U := ⋃ ms, (B ms : Set ℝ)` has `f₂ y = 0`.
  let U : Set ℝ := ⋃ ms ∈ (Finset.univ : Finset (Fin K_p × Fin (S_max + 1))), (B ms : Set ℝ)
  have hU_sub : U ⊆ Set.Ioi (0 : ℝ) := by
    intro y hy
    simp only [U, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨ms, hms⟩
    exact (B ms).mem_pos hms
  have hU_supp : ∀ y ∈ Set.Ioi (0 : ℝ), y ∉ U → f₁ (y / (p.val : ℝ) ^ d) * f₂ y / y ^ 2 = 0 := by
    intro y hy hyU
    have hf2_0 : f₂ y = 0 := by
      refine hf₂_out y fun i hi => ?_
      have hy_lo : D₀.lo ≤ y := D₀.lt.le.trans (hD₀_le.trans ((hbounds i).1.trans hi.1))
      -- Find unique `s : ℕ` with `p^s * D₀.lo ≤ y < p^(s+1) * D₀.lo`.
      obtain ⟨N_big, hN_big⟩ := pow_unbounded_of_one_lt (y / D₀.lo) hp_gt1
      have hne_s : ((Finset.range (N_big + 1)).filter fun s => (p.val : ℝ) ^ s * D₀.lo ≤ y).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa using hy_lo⟩⟩
      let s0 := ((Finset.range (N_big + 1)).filter fun s => (p.val : ℝ) ^ s * D₀.lo ≤ y).max' hne_s
      have hs0_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne_s)
      have hs0_le : (p.val : ℝ) ^ s0 * D₀.lo ≤ y := hs0_mem.2
      have hs0_hi : y < (p.val : ℝ) ^ s0 * D₀.hi := by
        have hper : D₀.hi = (p.val : ℝ) * D₀.lo := hD₀
        rw [hper, ← mul_assoc, ← pow_succ]
        by_cases hlast : s0 + 1 < N_big + 1
        · by_contra hge; push Not at hge
          have hm : s0 + 1 ∈ (Finset.range (N_big + 1)).filter fun s => (p.val : ℝ) ^ s * D₀.lo ≤ y :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlast, hge⟩
          have := Finset.le_max' _ (s0 + 1) hm
          omega
        · have hs0_eq : s0 = N_big := by have := Finset.mem_range.mp hs0_mem.1; omega
          rw [hs0_eq]
          have h1 : y < (p.val : ℝ) ^ N_big * D₀.lo := (div_lt_iff₀ D₀.pos).mp hN_big
          have h2 : (p.val : ℝ) ^ N_big * D₀.lo ≤ (p.val : ℝ) ^ (N_big + 1) * D₀.lo :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp_gt1.le (Nat.le_succ _)) D₀.pos.le
          linarith
      have hps_pos : 0 < (p.val : ℝ) ^ s0 := pow_pos hp_pos s0
      let u := y / (p.val : ℝ) ^ s0
      have huD : u ∈ (D₀ : Set ℝ) := by
        rw [Band.coe_eq, Set.mem_Ico]
        exact ⟨(le_div_iff₀ hps_pos).mpr (by linarith), (div_lt_iff₀ hps_pos).mpr (by linarith)⟩
      rw [← hD_union, Set.mem_iUnion] at huD
      obtain ⟨m, hm⟩ := huD
      have hps_u : (p.val : ℝ) ^ s0 * u = y := mul_div_cancel₀ y hps_pos.ne'
      by_cases hs_le : s0 ≤ S_max
      · apply hyU
        simp only [U, Set.mem_iUnion, exists_prop, Finset.mem_univ, true_and]
        refine ⟨(m, ⟨s0, Nat.lt_succ_of_le hs_le⟩), ?_⟩
        rw [Band.coe_eq, Set.mem_Ico, Band.lo_scale, Band.hi_scale]
        rw [Band.coe_eq, Set.mem_Ico] at hm
        exact ⟨by dsimp only [u] at hm; rw [mul_comm]; exact (le_div_iff₀ hps_pos).mp hm.1,
          by dsimp only [u] at hm; rw [mul_comm]; exact (div_lt_iff₀ hps_pos).mp hm.2⟩
      · exact hgt_Smax m s0 (not_le.mp hs_le) u hm i (hps_u.symm ▸ hi)
    rw [hf2_0, mul_zero, zero_div]
  -- Evaluate the integrand pointwise on each `B (m, s₂)`: it equals `const / y²`.
  let cVal : Fin K_p × Fin (S_max + 1) → ℝ := fun ms =>
    if hd : d ≤ ms.2.val then
      (pieceAt ms.1 ⟨ms.2.val - d, by omega⟩).elim 0 v₁ * (pieceAt ms.1 ms.2).elim 0 v₂
    else 0
  have hpt_on : ∀ (ms : Fin K_p × Fin (S_max + 1)) (y : ℝ),
      y ∈ (B ms : Set ℝ) →
      f₁ (y / (p.val : ℝ) ^ d) * f₂ y / y ^ 2 = cVal ms / y ^ 2 := by
    intro ⟨m, s₂⟩ y hy
    congr 1
    have hps2 : 0 < (p.val : ℝ) ^ s₂.val := pow_pos hp_pos s₂.val
    let u := y / (p.val : ℝ) ^ s₂.val
    have hu : u ∈ (D_k m : Set ℝ) := by
      rw [Band.coe_eq, Set.mem_Ico, Band.lo_scale, Band.hi_scale] at hy
      rw [Band.coe_eq, Set.mem_Ico]
      exact ⟨(le_div_iff₀ hps2).mpr (by linarith [hy.1]), (div_lt_iff₀ hps2).mpr (by linarith [hy.2])⟩
    have hy_eq : (p.val : ℝ) ^ s₂.val * u = y := mul_div_cancel₀ y hps2.ne'
    have hf2_eq : f₂ y = (pieceAt m s₂).elim 0 v₂ := by
      have hsp := hpieceAt m s₂
      cases hpa : pieceAt m s₂ with
      | none =>
        rw [hpa] at hsp; exact hf₂_out y fun i hi => hsp u hu i (hy_eq.symm ▸ hi)
      | some i =>
        rw [hpa] at hsp; exact hf₂_on i y (hy_eq ▸ hsp u hu)
    dsimp only [cVal]
    by_cases hd : d ≤ s₂.val
    · rw [dite_eq_left hd]
      have hdiv : y / (p.val : ℝ) ^ d = (p.val : ℝ) ^ (s₂.val - d) * u := by
        rw [← hy_eq, mul_div_right_comm, div_eq_mul_inv, ← pow_sub₀ (p.val : ℝ) hp_pos.ne' hd]
      have hf1_eq : f₁ (y / (p.val : ℝ) ^ d) = (pieceAt m ⟨s₂.val - d, by omega⟩).elim 0 v₁ := by
        rw [hdiv]
        have hsp := hpieceAt m ⟨s₂.val - d, by omega⟩
        cases hpa : pieceAt m ⟨s₂.val - d, by omega⟩ with
        | none =>
          rw [hpa] at hsp; exact hf₁_out _ (hsp u hu)
        | some i =>
          rw [hpa] at hsp; exact hf₁_on i _ (hsp u hu)
      rw [hf1_eq, hf2_eq]
    · rw [dite_eq_right hd]
      have hf1_0 : f₁ (y / (p.val : ℝ) ^ d) = 0 := by
        refine hf₁_out _ fun i hi => ?_
        have huD : u ∈ (D₀ : Set ℝ) := hD_union ▸ Set.mem_iUnion.mpr ⟨m, hu⟩
        have hlt_D0 : y / (p.val : ℝ) ^ d < D₀.hi := by
          have h1 : y < (p.val : ℝ) ^ s₂.val * D₀.hi := by
            rw [← hy_eq]; exact mul_lt_mul_of_pos_left huD.2 hps2
          have h2 : (p.val : ℝ) ^ s₂.val ≤ (p.val : ℝ) ^ d :=
            pow_le_pow_right₀ hp_gt1.le (by omega)
          have h3 : (p.val : ℝ) ^ s₂.val * D₀.hi ≤ (p.val : ℝ) ^ d * D₀.hi :=
            mul_le_mul_of_nonneg_right h2 D₀.hi_pos.le
          exact (div_lt_iff₀ (pow_pos hp_pos d)).mpr (by linarith)
        have hge_u : u_min ≤ y / (p.val : ℝ) ^ d := (hbounds i).1.trans hi.1
        linarith
      rw [hf1_0, zero_mul]
  -- Integrability on each `B ms` and evaluation `∫ y in B ms, c / y² = c * (B ms).width`.
  have hint_B : ∀ ms : Fin K_p × Fin (S_max + 1),
      IntegrableOn (fun y : ℝ => f₁ (y / (p.val : ℝ) ^ d) * f₂ y / y ^ 2) (B ms : Set ℝ) volume := by
    intro ms
    have hcont : ContinuousOn (fun y : ℝ => cVal ms / y ^ 2) (Set.Icc (B ms).lo (B ms).hi) :=
      continuousOn_const.div (continuousOn_pow 2) fun y hy =>
        pow_ne_zero 2 (lt_of_lt_of_le (B ms).pos hy.1).ne'
    have hint_c : IntegrableOn (fun y : ℝ => cVal ms / y ^ 2) (B ms : Set ℝ) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    exact hint_c.congr_fun (fun y hy => (hpt_on ms y hy).symm) (B ms).measurableSet
  have heval_B : ∀ ms : Fin K_p × Fin (S_max + 1),
      (∫ y in (B ms : Set ℝ), f₁ (y / (p.val : ℝ) ^ d) * f₂ y / y ^ 2) =
        cVal ms * (B ms).width := by
    intro ms
    rw [setIntegral_congr_fun (B ms).measurableSet (hpt_on ms)]
    have hrew : (∫ y in (B ms : Set ℝ), cVal ms / y ^ 2) =
        cVal ms * ∫ y in (B ms).lo..(B ms).hi, (y ^ 2)⁻¹ := by
      simp_rw [div_eq_mul_inv]
      rw [integral_const_mul, Band.coe_eq, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (B ms).lt.le]
    rw [hrew]
    congr 1
    have hderiv : ∀ y ∈ Set.uIcc (B ms).lo (B ms).hi,
        HasDerivAt (fun x : ℝ => -(x⁻¹)) ((y ^ 2)⁻¹) y := fun y hy => by
      rw [Set.uIcc_of_le (B ms).lt.le] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le (B ms).pos hy.1
      have h := (hasDerivAt_inv hy_pos.ne').neg
      change HasDerivAt (fun x : ℝ => -(x⁻¹)) (-(-(y ^ 2)⁻¹)) y at h
      rwa [neg_neg] at h
    have hint_inv : IntervalIntegrable (fun y : ℝ => (y ^ 2)⁻¹) volume (B ms).lo (B ms).hi :=
      ContinuousOn.intervalIntegrable ((continuousOn_pow 2).inv₀ fun y hy => by
        rw [Set.uIcc_of_le (B ms).lt.le] at hy
        exact pow_ne_zero 2 (lt_of_lt_of_le (B ms).pos hy.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
    unfold Band.width; ring
  -- Reduce `∫_{Ioi 0}` to `∫_U` and sum over `ms`!
  have hred_U : (∫ y in Set.Ioi (0 : ℝ), f₁ (y / (p.val : ℝ) ^ d) * f₂ y / y ^ 2) =
      ∫ y in U, f₁ (y / (p.val : ℝ) ^ d) * f₂ y / y ^ 2 := by
    have hU_meas : MeasurableSet U :=
      Finset.measurableSet_biUnion Finset.univ fun ms _ => (B ms).measurableSet
    symm
    rw [← Set.inter_eq_right.mpr hU_sub, ← setIntegral_indicator hU_meas]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    by_cases hyU : y ∈ U
    · rw [Set.indicator_of_mem hyU]
    · rw [Set.indicator_of_notMem hyU, hU_supp y hy hyU]
  rw [hred_U, MeasureTheory.integral_biUnion_finset (t := Finset.univ)
    (fun ms _ => (B ms).measurableSet) (fun a _ b _ hab => hB_disj hab) (fun ms _ => hint_B ms)]
  simp_rw [heval_B]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  dsimp only [B, cVal]
  rw [Band.width_scale, div_eq_mul_inv]
  split_ifs <;> ring

/-- **Local Contact Identity (`sum_width_pairContactSum_eq_C_local`)**:
for ANY `v : FinPlace (EM spec.base pf.M)`, ANY period refinement `(D_k, S_max, pieceAt)` of `part`,
ANY `LinearOrder` on `Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)`, and ANY profile `f` represented by
`fNat : ι → Gal(EM spec.base pf.M / ℚ) → ℕ` on `part`,
`∑ m, (D_k m).width * pairContactSum (reqOfProfile v pieceAt fNat m).slot (order) = (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v) fC fC).re`! -/
theorem sum_width_pairContactSum_eq_C_local {ι : Type} [Fintype ι] [DecidableEq ι]
    (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M))
    (part : SlotPartition ι)
    {u_min u_max : ℝ} (hu_min : 0 < u_min)
    (hbounds : ∀ i : ι, u_min ≤ (part.piece i).lo ∧ (part.piece i).hi ≤ u_max)
    (D₀ : Band) (hD₀ : Period v.resPrime D₀) (hD₀_le : D₀.hi ≤ u_min)
    {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option ι)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ m : Fin K_p, (D_k m : Set ℝ)) = (D₀ : Set ℝ))
    (hgt_Smax : ∀ (m : Fin K_p) (s : ℕ), S_max < s →
      ∀ u ∈ (D_k m : Set ℝ), ∀ i : ι, (v.resPrime.val : ℝ) ^ s * u ∉ (part.piece i : Set ℝ))
    (hpieceAt : ∀ (m : Fin K_p) (s : Fin (S_max + 1)),
      match pieceAt m s with
      | some i => ∀ u ∈ (D_k m : Set ℝ), (v.resPrime.val : ℝ) ^ s.val * u ∈ (part.piece i : Set ℝ)
      | none => ∀ u ∈ (D_k m : Set ℝ), ∀ i : ι, (v.resPrime.val : ℝ) ^ s.val * u ∉ (part.piece i : Set ℝ))
    (f : pf.F_data.G → ℝ → ℝ) (fNat : ι → Gal(EM spec.base pf.M / ℚ) → ℕ)
    (hf_on : ∀ i g, ∀ u ∈ (part.piece i : Set ℝ),
      f (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = (fNat i g : ℝ))
    (hf_out : ∀ g u, (∀ i, u ∉ (part.piece i : Set ℝ)) →
      f (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = 0)
    [LinearOrder (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ))] :
    ∑ m : Fin K_p, (D_k m).width *
        pairContactSum (p := v.resPrime) (K := EM spec.base pf.M)
          (reqOfProfile v pieceAt fNat m).slot
          (fun a => ((reqOfProfile v pieceAt fNat m).order a : ℝ)) =
      (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
        (fun g u => (f g u : ℂ)) (fun g u => (f g u : ℂ))).re := by
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  let p := v.resPrime
  let pl := pf.F_data.place p.val (placeIdxOf pf v)
  let fC : pf.F_data.G → ℝ → ℂ := fun g u => (f g u : ℂ)
  -- Helper: real-valued `K_corr` satisfies `K_corr (fC g₁) (fC g₂) y` has `im = 0`.
  have hK_im : ∀ (g₁ g₂ : pf.F_data.G) (y : ℝ), (K_corr (fC g₁) (fC g₂) y).im = 0 := fun g₁ g₂ y => by
    unfold K_corr fC
    have hfun : (fun u : ℝ => (f g₁ (u / y) : ℂ) * star (f g₂ u : ℂ) / (u : ℂ) ^ 2) =
        fun u : ℝ => ((f g₁ (u / y) * f g₂ u / u ^ 2 : ℝ) : ℂ) := by
      ext u; simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; rfl
    rw [hfun, integral_complex_ofReal, Complex.ofReal_im]
  -- Evaluate `(K_corr (fC g₁) (fC g₂) (p^d)).re` using `K_corr_period_folded`.
  have hK_fold : ∀ (g₁ g₂ : pf.F_data.G) (d : ℕ),
      (K_corr (fC g₁) (fC g₂) ((p.val : ℝ) ^ d)).re =
        ∑ m : Fin K_p, (D_k m).width *
          ∑ s₂ : Fin (S_max + 1),
            if hd : d ≤ s₂.val then
              ((p.val : ℝ) ^ s₂.val)⁻¹ *
                ((pieceAt m ⟨s₂.val - d, by omega⟩).elim 0 (fun i => (fNat i (eG.symm g₁) : ℝ)) *
                 (pieceAt m s₂).elim 0 (fun i => (fNat i (eG.symm g₂) : ℝ)))
            else 0 := fun g₁ g₂ d =>
    K_corr_period_folded p part hu_min hbounds D₀ hD₀ hD₀_le D_k pieceAt
      hD_disj hD_union hgt_Smax hpieceAt (f g₁) (f g₂)
      (fun i => (fNat i (eG.symm g₁) : ℝ)) (fun i => (fNat i (eG.symm g₂) : ℝ))
      (fun i u hu => by simpa [eG] using hf_on i (eG.symm g₁) u hu)
      (fun u hu => by simpa [eG] using hf_out (eG.symm g₁) u hu)
      (fun i u hu => by simpa [eG] using hf_on i (eG.symm g₂) u hu)
      (fun u hu => by simpa [eG] using hf_out (eG.symm g₂) u hu) d
  -- For `j ≥ S_max`, `d = j + 1 > S_max`, so `K_corr ... (p^(j+1)) = 0`!
  have hK_zero_large : ∀ (g₁ g₂ : pf.F_data.G) (j : ℕ), S_max ≤ j →
      K_corr (fC g₁) (fC g₂) ((p.val : ℝ) ^ (j + 1)) = 0 := by
    intro g₁ g₂ j hj
    apply Complex.ext
    · rw [Complex.zero_re, hK_fold g₁ g₂ (j + 1)]
      refine Finset.sum_eq_zero fun m _ => ?_
      have h0 : ∑ s₂ : Fin (S_max + 1),
          (if hd : j + 1 ≤ s₂.val then
            ((p.val : ℝ) ^ s₂.val)⁻¹ *
              ((pieceAt m ⟨s₂.val - (j + 1), by omega⟩).elim 0 (fun i => (fNat i (eG.symm g₁) : ℝ)) *
               (pieceAt m s₂).elim 0 (fun i => (fNat i (eG.symm g₂) : ℝ)))
          else 0) = 0 :=
        Finset.sum_eq_zero fun s₂ _ => dite_eq_right (by omega)
      rw [h0, mul_zero]
    · rw [Complex.zero_im, hK_im]
  -- Rewrite the RHS `(C_local_inner ...).re` explicitly as a finite sum over `j ∈ Finset.range S_max` + equal-shift term!
  have hRHS : (C_local_inner pf.F_data p.val (placeIdxOf pf v) fC fC).re =
      (Real.log p.val / (Fintype.card pl.inertia : ℝ)) *
        (∑ j ∈ Finset.range S_max, ∑ g : pf.F_data.G, ∑ σ : pl.inertia,
          (K_corr (fC g) (fC (pl.frob ^ (j + 1) * σ.1 * g)) ((p.val : ℝ) ^ (j + 1))).re) +
      (1 / 2 : ℝ) * ∑ σ : pf.F_data.G, pl.contactWeight σ *
        ∑ g : pf.F_data.G, (K_corr (fC g) (fC (σ * g)) 1).re := by
    unfold C_local_inner
    have htsum_eq :
        (∑' j : ℕ, ∑ g : pf.F_data.G, ∑ σ : pl.inertia,
          (1 / 2 : ℂ) * (K_corr (fC g) (fC (pl.frob ^ (j + 1) * σ.1 * g)) ((p.val : ℝ) ^ (j + 1)) +
            star (K_corr (fC g) (fC (pl.frob ^ (j + 1) * σ.1 * g)) ((p.val : ℝ) ^ (j + 1))))) =
        ∑ j ∈ Finset.range S_max, ∑ g : pf.F_data.G, ∑ σ : pl.inertia,
          (((K_corr (fC g) (fC (pl.frob ^ (j + 1) * σ.1 * g)) ((p.val : ℝ) ^ (j + 1))).re : ℝ) : ℂ) := by
      rw [tsum_eq_sum (s := Finset.range S_max)]
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ =>
          Finset.sum_congr rfl fun σ _ => ?_
        apply Complex.ext
        · simp; ring
        · simp [hK_im]
      · intro j hj
        rw [Finset.mem_range, not_lt] at hj
        refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun σ _ => ?_
        rw [hK_zero_large g _ j hj, star_zero, add_zero, mul_zero]
    rw [htsum_eq]
    have hsum1 : (∑ j ∈ Finset.range S_max, ∑ g : pf.F_data.G, ∑ σ : pl.inertia,
          (((K_corr (fC g) (fC (pl.frob ^ (j + 1) * σ.1 * g)) ((p.val : ℝ) ^ (j + 1))).re : ℝ) : ℂ)) =
        (((∑ j ∈ Finset.range S_max, ∑ g : pf.F_data.G, ∑ σ : pl.inertia,
          (K_corr (fC g) (fC (pl.frob ^ (j + 1) * σ.1 * g)) ((p.val : ℝ) ^ (j + 1))).re) : ℝ) : ℂ) := by
      push_cast; rfl
    have hsum2 : (∑ σ : pf.F_data.G, (pl.contactWeight σ : ℂ) *
          ∑ g : pf.F_data.G, K_corr (fC g) (fC (σ * g)) 1) =
        (((∑ σ : pf.F_data.G, pl.contactWeight σ *
          ∑ g : pf.F_data.G, (K_corr (fC g) (fC (σ * g)) 1).re) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.ofReal_sum, Complex.ofReal_mul]
      · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.ofReal_im]
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [Finset.sum_eq_zero fun g _ => hK_im g (σ * g) 1, mul_zero]
    change (((Real.log p.val / (Fintype.card pl.inertia : ℝ) : ℝ) : ℂ) * _ +
        (1 / 2 : ℂ) * _).re = _
    rw [hsum1, hsum2, Complex.add_re]
    have hre1 : (((Real.log p.val / (Fintype.card pl.inertia : ℝ) : ℝ) : ℂ) *
        (((∑ j ∈ Finset.range S_max, ∑ g : pf.F_data.G, ∑ σ : pl.inertia,
          (K_corr (fC g) (fC (pl.frob ^ (j + 1) * σ.1 * g)) ((p.val : ℝ) ^ (j + 1))).re) : ℝ) : ℂ)).re =
        (Real.log p.val / (Fintype.card pl.inertia : ℝ)) *
          ∑ j ∈ Finset.range S_max, ∑ g : pf.F_data.G, ∑ σ : pl.inertia,
            (K_corr (fC g) (fC (pl.frob ^ (j + 1) * σ.1 * g)) ((p.val : ℝ) ^ (j + 1))).re := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have hre2 : ((1 / 2 : ℂ) *
        (((∑ σ : pf.F_data.G, pl.contactWeight σ *
          ∑ g : pf.F_data.G, (K_corr (fC g) (fC (σ * g)) 1).re) : ℝ) : ℂ)).re =
        (1 / 2 : ℝ) * ∑ σ : pf.F_data.G, pl.contactWeight σ *
          ∑ g : pf.F_data.G, (K_corr (fC g) (fC (σ * g)) 1).re := by
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hhalf, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre1, hre2]
  -- Now expand the LHS using `pairContactSum_eq_half_sum` and `slotContact_eq_F_data`, splitting
  -- into `s₁ = s₂`, `s₁ < s₂`, and `s₂ < s₁`!
  let ordM : Fin K_p → Fin (S_max + 1) → Gal(EM spec.base pf.M / ℚ) → ℝ :=
    fun m s g => ((reqOfProfile (pf := pf) v pieceAt fNat m).order (s, g) : ℝ)
  have hord_cast : ∀ m s g, ordM m s g = (pieceAt m s).elim (0 : ℝ) (fun i => (fNat i g : ℝ)) := by
    intro m s g
    dsimp only [ordM, reqOfProfile]
    cases pieceAt m s with
    | none => simp
    | some i => rfl
  have hLHS_m : ∀ m : Fin K_p,
      pairContactSum (p := p) (K := EM spec.base pf.M)
        (reqOfProfile v pieceAt fNat m).slot
        (fun a => ((reqOfProfile v pieceAt fNat m).order a : ℝ)) =
      (1 / 2 : ℝ) * (∑ s : Fin (S_max + 1), ((p.val : ℝ) ^ s.val)⁻¹ *
        ∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ g₂ : Gal(EM spec.base pf.M / ℚ),
          ordM m s g₁ * ordM m s g₂ * pl.contactWeight (eG g₂ * (eG g₁)⁻¹)) +
      (Real.log p.val / (Fintype.card pl.inertia : ℝ)) *
        (∑ s₁ : Fin (S_max + 1), ∑ s₂ : Fin (S_max + 1),
          if s₁ < s₂ then
            ((p.val : ℝ) ^ s₂.val)⁻¹ *
              ∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ σ : pl.inertia,
                ordM m s₁ g₁ * ordM m s₂ (eG.symm (pl.frob ^ (s₂.val - s₁.val) * σ.1 * eG g₁))
          else 0) := by
    intro m
    have hdiag0 : ∀ a : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ),
        slotContact (p := p) (K := EM spec.base pf.M)
          ((reqOfProfile v pieceAt fNat m).slot a) ((reqOfProfile v pieceAt fNat m).slot a) = 0 := by
      intro ⟨s, g⟩
      change slotContact (p := p) (K := EM spec.base pf.M) (s.val, Jets.emb v g⁻¹) (s.val, Jets.emb v g⁻¹) = 0
      rw [slotContact_eq_F_data pf v s.val s.val g g, ite_eq_left rfl, mul_inv_cancel,
        pl.contactWeight_outside 1 (Or.inr rfl), mul_zero]
    rw [pairContactSum_eq_half_sum _ _ hdiag0]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    -- Split each `(s₁, s₂)` pair into `s₁ = s₂`, `s₁ < s₂`, `s₂ < s₁`.
    let T_eq : Fin (S_max + 1) → Fin (S_max + 1) → ℝ := fun s₁ s₂ =>
      if s₁ = s₂ then
        ((p.val : ℝ) ^ s₁.val)⁻¹ *
          ∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ g₂ : Gal(EM spec.base pf.M / ℚ),
            ordM m s₁ g₁ * ordM m s₂ g₂ * pl.contactWeight (eG g₂ * (eG g₁)⁻¹)
      else 0
    let T_lt : Fin (S_max + 1) → Fin (S_max + 1) → ℝ := fun s₁ s₂ =>
      if s₁ < s₂ then
        (Real.log p.val / (Fintype.card pl.inertia : ℝ)) *
          ((p.val : ℝ) ^ s₂.val)⁻¹ *
            ∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ σ : pl.inertia,
              ordM m s₁ g₁ * ordM m s₂ (eG.symm (pl.frob ^ (s₂.val - s₁.val) * σ.1 * eG g₁))
      else 0
    have hsum_g2 : ∀ (s₁ s₂ : Fin (S_max + 1)) (d : ℕ) (g₁ : Gal(EM spec.base pf.M / ℚ)),
        (∑ g₂ : Gal(EM spec.base pf.M / ℚ),
          ordM m s₁ g₁ * ordM m s₂ g₂ *
            if ∃ σ ∈ pl.inertia, eG g₂ = pl.frob ^ d * σ * eG g₁ then
              ((p.val : ℝ) ^ s₂.val)⁻¹ * (Real.log p.val / (Fintype.card pl.inertia : ℝ))
            else 0) =
        (Real.log p.val / (Fintype.card pl.inertia : ℝ)) * ((p.val : ℝ) ^ s₂.val)⁻¹ *
          ∑ σ : pl.inertia, ordM m s₁ g₁ * ordM m s₂ (eG.symm (pl.frob ^ d * σ.1 * eG g₁)) := by
      intro s₁ s₂ d g₁
      -- For fixed `(d, g₁, g₂)`, `[∃ σ ∈ I, eG g₂ = frob^d * σ * eG g₁] = ∑ σ : I, [eG g₂ = frob^d * σ * eG g₁]`!
      have hind_eq : ∀ g₂ : Gal(EM spec.base pf.M / ℚ),
          (if ∃ σ ∈ pl.inertia, eG g₂ = pl.frob ^ d * σ * eG g₁ then (1 : ℝ) else 0) =
            ∑ σ : pl.inertia, if g₂ = eG.symm (pl.frob ^ d * σ.1 * eG g₁) then (1 : ℝ) else 0 := by
        intro g₂
        by_cases hex : ∃ σ ∈ pl.inertia, eG g₂ = pl.frob ^ d * σ * eG g₁
        · rw [ite_eq_left hex]
          obtain ⟨σ₀, hσ₀, hEq⟩ := hex
          rw [Finset.sum_eq_single (⟨σ₀, hσ₀⟩ : pl.inertia)]
          · have hg2 : g₂ = eG.symm (pl.frob ^ d * σ₀ * eG g₁) := by
              apply eG.injective; rw [MulEquiv.apply_symm_apply]; exact hEq
            rw [ite_eq_left hg2]
          · intro σ _ hne
            refine ite_eq_right fun hg2 => hne (Subtype.ext ?_)
            have h1 : eG g₂ = pl.frob ^ d * σ.1 * eG g₁ := by
              have := congrArg eG hg2; rwa [MulEquiv.apply_symm_apply] at this
            have h2 : pl.frob ^ d * σ.1 * eG g₁ = pl.frob ^ d * σ₀ * eG g₁ := h1.symm.trans hEq
            exact mul_left_cancel (mul_right_cancel h2)
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [ite_eq_right hex]
          symm
          refine Finset.sum_eq_zero fun σ _ => ite_eq_right fun hg2 => hex ?_
          refine ⟨σ.1, σ.2, ?_⟩
          have := congrArg eG hg2; rwa [MulEquiv.apply_symm_apply] at this
      have hterm : ∀ g₂ : Gal(EM spec.base pf.M / ℚ),
          (ordM m s₁ g₁ * ordM m s₂ g₂ *
            if ∃ σ ∈ pl.inertia, eG g₂ = pl.frob ^ d * σ * eG g₁ then
              ((p.val : ℝ) ^ s₂.val)⁻¹ * (Real.log p.val / (Fintype.card pl.inertia : ℝ))
            else 0) =
          (Real.log p.val / (Fintype.card pl.inertia : ℝ)) * ((p.val : ℝ) ^ s₂.val)⁻¹ *
            ∑ σ : pl.inertia,
              if g₂ = eG.symm (pl.frob ^ d * σ.1 * eG g₁) then ordM m s₁ g₁ * ordM m s₂ g₂ else 0 := by
        intro g₂
        have h1 : (if ∃ σ ∈ pl.inertia, eG g₂ = pl.frob ^ d * σ * eG g₁ then
              ((p.val : ℝ) ^ s₂.val)⁻¹ * (Real.log p.val / (Fintype.card pl.inertia : ℝ)) else 0) =
            ((p.val : ℝ) ^ s₂.val)⁻¹ * (Real.log p.val / (Fintype.card pl.inertia : ℝ)) *
              (if ∃ σ ∈ pl.inertia, eG g₂ = pl.frob ^ d * σ * eG g₁ then (1 : ℝ) else 0) := by
          split_ifs <;> ring
        rw [h1, hind_eq g₂]
        rw [show ordM m s₁ g₁ * ordM m s₂ g₂ * (((p.val : ℝ) ^ s₂.val)⁻¹ *
              (Real.log p.val / (Fintype.card pl.inertia : ℝ)) *
              ∑ σ : pl.inertia, if g₂ = eG.symm (pl.frob ^ d * σ.1 * eG g₁) then (1 : ℝ) else 0) =
            (Real.log p.val / (Fintype.card pl.inertia : ℝ)) * ((p.val : ℝ) ^ s₂.val)⁻¹ *
              ((ordM m s₁ g₁ * ordM m s₂ g₂) *
                ∑ σ : pl.inertia, if g₂ = eG.symm (pl.frob ^ d * σ.1 * eG g₁) then (1 : ℝ) else 0) by ring]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_ite_eq' Finset.univ (eG.symm (pl.frob ^ d * σ.1 * eG g₁))]
      simp
    have hpair_split : ∀ (s₁ s₂ : Fin (S_max + 1)),
        (∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ g₂ : Gal(EM spec.base pf.M / ℚ),
          ((reqOfProfile v pieceAt fNat m).order (s₁, g₁) : ℝ) *
          ((reqOfProfile v pieceAt fNat m).order (s₂, g₂) : ℝ) *
          slotContact (p := p) (K := EM spec.base pf.M)
            ((reqOfProfile v pieceAt fNat m).slot (s₁, g₁))
            ((reqOfProfile v pieceAt fNat m).slot (s₂, g₂))) =
        T_eq s₁ s₂ + T_lt s₁ s₂ + T_lt s₂ s₁ := by
      intro s₁ s₂
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · have hne : s₁.val ≠ s₂.val := (Fin.lt_def.mp hlt).ne
        have hlt_v : s₁.val < s₂.val := Fin.lt_def.mp hlt
        dsimp only [T_eq, T_lt]
        rw [ite_eq_right hlt.ne, ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), zero_add, add_zero]
        have hrew : ∀ g₁ g₂ : Gal(EM spec.base pf.M / ℚ),
            ((reqOfProfile v pieceAt fNat m).order (s₁, g₁) : ℝ) *
            ((reqOfProfile v pieceAt fNat m).order (s₂, g₂) : ℝ) *
            slotContact (p := p) (K := EM spec.base pf.M)
              ((reqOfProfile v pieceAt fNat m).slot (s₁, g₁))
              ((reqOfProfile v pieceAt fNat m).slot (s₂, g₂)) =
            ordM m s₁ g₁ * ordM m s₂ g₂ *
              if ∃ σ ∈ pl.inertia, eG g₂ = pl.frob ^ (s₂.val - s₁.val) * σ * eG g₁ then
                ((p.val : ℝ) ^ s₂.val)⁻¹ * (Real.log p.val / (Fintype.card pl.inertia : ℝ))
              else 0 := fun g₁ g₂ => by
          dsimp only [reqOfProfile, ordM]
          rw [slotContact_eq_F_data pf v s₁.val s₂.val g₁ g₂, ite_eq_right hne, ite_eq_left hlt_v]
        simp_rw [hrew, hsum_g2 s₁ s₂ (s₂.val - s₁.val), ← Finset.mul_sum]
      · dsimp only [T_eq, T_lt]
        rw [ite_eq_left rfl, ite_eq_right (lt_irrefl _), add_zero, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₂ _ => ?_
        dsimp only [reqOfProfile, ordM]
        rw [slotContact_eq_F_data pf v s₁.val s₁.val g₁ g₂, ite_eq_left rfl]
        ring
      · have hne : s₁.val ≠ s₂.val := (Fin.lt_def.mp hgt).ne'
        have hnlt_v : ¬ (s₁.val < s₂.val) := not_lt.mpr (Fin.lt_def.mp hgt).le
        dsimp only [T_eq, T_lt]
        rw [ite_eq_right hgt.ne', ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, zero_add, zero_add]
        rw [Finset.sum_comm]
        have hrew : ∀ g₂ g₁ : Gal(EM spec.base pf.M / ℚ),
            ((reqOfProfile v pieceAt fNat m).order (s₁, g₁) : ℝ) *
            ((reqOfProfile v pieceAt fNat m).order (s₂, g₂) : ℝ) *
            slotContact (p := p) (K := EM spec.base pf.M)
              ((reqOfProfile v pieceAt fNat m).slot (s₁, g₁))
              ((reqOfProfile v pieceAt fNat m).slot (s₂, g₂)) =
            ordM m s₂ g₂ * ordM m s₁ g₁ *
              if ∃ σ ∈ pl.inertia, eG g₁ = pl.frob ^ (s₁.val - s₂.val) * σ * eG g₂ then
                ((p.val : ℝ) ^ s₁.val)⁻¹ * (Real.log p.val / (Fintype.card pl.inertia : ℝ))
              else 0 := fun g₂ g₁ => by
          dsimp only [reqOfProfile, ordM]
          rw [slotContact_eq_F_data pf v s₁.val s₂.val g₁ g₂, ite_eq_right hne, ite_eq_right hnlt_v]
          ring
        simp_rw [hrew, hsum_g2 s₂ s₁ (s₁.val - s₂.val), ← Finset.mul_sum]
    -- Rearrange `∑ s₁, ∑ g₁, ∑ s₂, ∑ g₂` to `∑ s₁, ∑ s₂, ∑ g₁, ∑ g₂`
    have hrearr : (∑ s₁ : Fin (S_max + 1), ∑ g₁ : Gal(EM spec.base pf.M / ℚ),
          ∑ s₂ : Fin (S_max + 1), ∑ g₂ : Gal(EM spec.base pf.M / ℚ),
            ((reqOfProfile v pieceAt fNat m).order (s₁, g₁) : ℝ) *
            ((reqOfProfile v pieceAt fNat m).order (s₂, g₂) : ℝ) *
            slotContact (p := p) (K := EM spec.base pf.M)
              ((reqOfProfile v pieceAt fNat m).slot (s₁, g₁))
              ((reqOfProfile v pieceAt fNat m).slot (s₂, g₂))) =
        (∑ s₁ : Fin (S_max + 1), ∑ s₂ : Fin (S_max + 1), T_eq s₁ s₂) +
        2 * (∑ s₁ : Fin (S_max + 1), ∑ s₂ : Fin (S_max + 1), T_lt s₁ s₂) := by
      have hcomm : ∀ s₁ : Fin (S_max + 1),
          (∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ s₂ : Fin (S_max + 1), ∑ g₂ : Gal(EM spec.base pf.M / ℚ),
            ((reqOfProfile v pieceAt fNat m).order (s₁, g₁) : ℝ) *
            ((reqOfProfile v pieceAt fNat m).order (s₂, g₂) : ℝ) *
            slotContact (p := p) (K := EM spec.base pf.M)
              ((reqOfProfile v pieceAt fNat m).slot (s₁, g₁))
              ((reqOfProfile v pieceAt fNat m).slot (s₂, g₂))) =
          ∑ s₂ : Fin (S_max + 1), (T_eq s₁ s₂ + T_lt s₁ s₂ + T_lt s₂ s₁) := fun s₁ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s₂ _ => hpair_split s₁ s₂
      simp_rw [hcomm, Finset.sum_add_distrib]
      have hswap : (∑ s₁ : Fin (S_max + 1), ∑ s₂ : Fin (S_max + 1), T_lt s₂ s₁) =
          ∑ s₁ : Fin (S_max + 1), ∑ s₂ : Fin (S_max + 1), T_lt s₁ s₂ := Finset.sum_comm
      rw [hswap]; ring
    rw [hrearr]
    have hTeq_sum : (∑ s₁ : Fin (S_max + 1), ∑ s₂ : Fin (S_max + 1), T_eq s₁ s₂) =
        ∑ s : Fin (S_max + 1), ((p.val : ℝ) ^ s.val)⁻¹ *
          ∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ g₂ : Gal(EM spec.base pf.M / ℚ),
            ordM m s g₁ * ordM m s g₂ * pl.contactWeight (eG g₂ * (eG g₁)⁻¹) := by
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      dsimp only [T_eq]
      rw [Finset.sum_eq_single s₁]
      · rw [ite_eq_left rfl]
      · intro s₂ _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hnot; exact absurd (Finset.mem_univ s₁) hnot
    have hTlt_sum : (∑ s₁ : Fin (S_max + 1), ∑ s₂ : Fin (S_max + 1), T_lt s₁ s₂) =
        (Real.log p.val / (Fintype.card pl.inertia : ℝ)) *
          ∑ s₁ : Fin (S_max + 1), ∑ s₂ : Fin (S_max + 1),
            if s₁ < s₂ then
              ((p.val : ℝ) ^ s₂.val)⁻¹ *
                ∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ σ : pl.inertia,
                  ordM m s₁ g₁ * ordM m s₂ (eG.symm (pl.frob ^ (s₂.val - s₁.val) * σ.1 * eG g₁))
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      dsimp only [T_lt]
      split_ifs <;> ring
    rw [hTeq_sum, hTlt_sum]
    ring
  -- Combine `hLHS_m` across `m : Fin K_p` and match the two pieces of `hRHS`!
  simp_rw [hLHS_m, mul_add, Finset.sum_add_distrib]
  rw [hRHS]
  conv_rhs => rw [add_comm]
  congr 1
  · -- Match equal-shift term (`d = 0`, `y = p^0 = 1`)
    have hK1 : ∀ σ g : pf.F_data.G, (K_corr (fC g) (fC (σ * g)) 1).re =
        ∑ m : Fin K_p, (D_k m).width *
          ∑ s : Fin (S_max + 1), ((p.val : ℝ) ^ s.val)⁻¹ *
            (ordM m s (eG.symm g) * ordM m s (eG.symm (σ * g))) := fun σ g => by
      have h0 := hK_fold g (σ * g) 0
      rw [pow_zero] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [dite_eq_left (Nat.zero_le s.val)]
      simp only [Nat.sub_zero, Fin.eta, ← hord_cast]
    simp_rw [hK1]
    -- Push `∑ m, (D_k m).width * ...` to the outside on the RHS, change variables `(g₁, g₂) ↔ (g, σ * g)`!
    have hrew_R : (1 / 2 : ℝ) * (∑ σ : pf.F_data.G, pl.contactWeight σ *
          ∑ g : pf.F_data.G, ∑ m : Fin K_p, (D_k m).width *
            ∑ s : Fin (S_max + 1), ((p.val : ℝ) ^ s.val)⁻¹ *
              (ordM m s (eG.symm g) * ordM m s (eG.symm (σ * g)))) =
        ∑ m : Fin K_p, (D_k m).width *
          ((1 / 2 : ℝ) * ∑ s : Fin (S_max + 1), ((p.val : ℝ) ^ s.val)⁻¹ *
            ∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ g₂ : Gal(EM spec.base pf.M / ℚ),
              ordM m s g₁ * ordM m s g₂ * pl.contactWeight (eG g₂ * (eG g₁)⁻¹)) := by
      have hstep1 : ∀ σ : pf.F_data.G,
          (∑ g : pf.F_data.G, ∑ m : Fin K_p, (D_k m).width *
            ∑ s : Fin (S_max + 1), ((p.val : ℝ) ^ s.val)⁻¹ *
              (ordM m s (eG.symm g) * ordM m s (eG.symm (σ * g)))) =
          ∑ m : Fin K_p, (D_k m).width *
            ∑ s : Fin (S_max + 1), ((p.val : ℝ) ^ s.val)⁻¹ *
              ∑ g : pf.F_data.G, ordM m s (eG.symm g) * ordM m s (eG.symm (σ * g)) := fun σ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
      simp_rw [hstep1]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      rw [← Equiv.sum_comp eG.toEquiv]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      let eShift : Gal(EM spec.base pf.M / ℚ) ≃ pf.F_data.G :=
        eG.toEquiv.trans (Equiv.mulRight (eG g₁)⁻¹)
      rw [← Equiv.sum_comp eShift]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      have hmul : eShift g₂ * eG.toEquiv g₁ = eG g₂ := by
        change eG g₂ * (eG g₁)⁻¹ * eG g₁ = eG g₂; group
      have hsym1 : eG.symm (eG.toEquiv g₁) = g₁ := eG.symm_apply_apply g₁
      have hsym2 : eG.symm (eShift g₂ * eG.toEquiv g₁) = g₂ := by
        rw [hmul, eG.symm_apply_apply]
      rw [hsym1, hsym2]
      change (1 / 2 : ℝ) * (pl.contactWeight (eG g₂ * (eG g₁)⁻¹) *
        ((D_k m).width * (((p.val : ℝ) ^ s.val)⁻¹ * (ordM m s g₁ * ordM m s g₂)))) =
        (D_k m).width * ((1 / 2 : ℝ) * (((p.val : ℝ) ^ s.val)⁻¹ *
          (ordM m s g₁ * ordM m s g₂ * pl.contactWeight (eG g₂ * (eG g₁)⁻¹))))
      ring
    exact hrew_R.symm
  · -- Match strictly-increasing shift term (`s₁ < s₂`, `j = s₂ - s₁ - 1 ∈ range S_max`)
    simp_rw [hK_fold]
    have hrew_L : (∑ m : Fin K_p, (D_k m).width *
          ((Real.log p.val / (Fintype.card pl.inertia : ℝ)) *
            ∑ s₁ : Fin (S_max + 1), ∑ s₂ : Fin (S_max + 1),
              if s₁ < s₂ then
                ((p.val : ℝ) ^ s₂.val)⁻¹ *
                  ∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ σ : pl.inertia,
                    ordM m s₁ g₁ * ordM m s₂ (eG.symm (pl.frob ^ (s₂.val - s₁.val) * σ.1 * eG g₁))
              else 0)) =
        (Real.log p.val / (Fintype.card pl.inertia : ℝ)) *
          ∑ j ∈ Finset.range S_max, ∑ g : pf.F_data.G, ∑ σ : pl.inertia,
            ∑ m : Fin K_p, (D_k m).width *
              ∑ s₂ : Fin (S_max + 1),
                if hd : j + 1 ≤ s₂.val then
                  ((p.val : ℝ) ^ s₂.val)⁻¹ *
                    ((pieceAt m ⟨s₂.val - (j + 1), by omega⟩).elim 0 (fun i => (fNat i (eG.symm g) : ℝ)) *
                     (pieceAt m s₂).elim 0 (fun i => (fNat i (eG.symm (pl.frob ^ (j + 1) * σ.1 * g)) : ℝ)))
                else 0 := by
      simp_rw [mul_left_comm (D_k _).width (Real.log p.val / (Fintype.card pl.inertia : ℝ))]
      rw [← Finset.mul_sum]
      congr 1
      -- Swap `m` to the inside on the RHS so we match piece-by-piece for each `m : Fin K_p`!
      have hswap_R :
          (∑ j ∈ Finset.range S_max, ∑ g : pf.F_data.G, ∑ σ : pl.inertia,
            ∑ m : Fin K_p, (D_k m).width *
              ∑ s₂ : Fin (S_max + 1),
                if hd : j + 1 ≤ s₂.val then
                  ((p.val : ℝ) ^ s₂.val)⁻¹ *
                    ((pieceAt m ⟨s₂.val - (j + 1), by omega⟩).elim 0 (fun i => (fNat i (eG.symm g) : ℝ)) *
                     (pieceAt m s₂).elim 0 (fun i => (fNat i (eG.symm (pl.frob ^ (j + 1) * σ.1 * g)) : ℝ)))
                else 0) =
          ∑ m : Fin K_p, (D_k m).width *
            ∑ j ∈ Finset.range S_max, ∑ s₂ : Fin (S_max + 1),
              if hd : j + 1 ≤ s₂.val then
                ((p.val : ℝ) ^ s₂.val)⁻¹ *
                  ∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ σ : pl.inertia,
                    ordM m ⟨s₂.val - (j + 1), by omega⟩ g₁ *
                      ordM m s₂ (eG.symm (pl.frob ^ (j + 1) * σ.1 * eG g₁))
              else 0 := by
        simp_rw [Finset.sum_comm (s := Finset.univ (α := pl.inertia)) (t := Finset.univ (α := Fin K_p)),
          Finset.sum_comm (s := Finset.univ (α := pf.F_data.G)) (t := Finset.univ (α := Fin K_p)),
          Finset.sum_comm (s := Finset.range S_max) (t := Finset.univ (α := Fin K_p))]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpull : (∑ g : pf.F_data.G, ∑ σ : pl.inertia, (D_k m).width *
            ∑ s₂ : Fin (S_max + 1),
              if hd : j + 1 ≤ s₂.val then
                ((p.val : ℝ) ^ s₂.val)⁻¹ *
                  ((pieceAt m ⟨s₂.val - (j + 1), by omega⟩).elim 0 (fun i => (fNat i (eG.symm g) : ℝ)) *
                   (pieceAt m s₂).elim 0 (fun i => (fNat i (eG.symm (pl.frob ^ (j + 1) * σ.1 * g)) : ℝ)))
              else 0) =
            (D_k m).width * ∑ g : pf.F_data.G, ∑ σ : pl.inertia,
              ∑ s₂ : Fin (S_max + 1),
                if hd : j + 1 ≤ s₂.val then
                  ((p.val : ℝ) ^ s₂.val)⁻¹ *
                    ((pieceAt m ⟨s₂.val - (j + 1), by omega⟩).elim 0 (fun i => (fNat i (eG.symm g) : ℝ)) *
                     (pieceAt m s₂).elim 0 (fun i => (fNat i (eG.symm (pl.frob ^ (j + 1) * σ.1 * g)) : ℝ)))
                else 0 := by
          simp_rw [← Finset.mul_sum]
        rw [hpull]
        congr 1
        simp_rw [Finset.sum_comm (s := Finset.univ (α := pl.inertia)) (t := Finset.univ (α := Fin (S_max + 1)))]
        rw [Finset.sum_comm (s := Finset.univ (α := pf.F_data.G)) (t := Finset.univ (α := Fin (S_max + 1)))]
        refine Finset.sum_congr rfl fun s₂ _ => ?_
        by_cases hd : j + 1 ≤ s₂.val
        · simp only [dite_eq_left hd]
          have hpull2 : (∑ g : pf.F_data.G, ∑ σ : pl.inertia,
              ((p.val : ℝ) ^ s₂.val)⁻¹ *
                ((pieceAt m ⟨s₂.val - (j + 1), by omega⟩).elim 0 (fun i => (fNat i (eG.symm g) : ℝ)) *
                 (pieceAt m s₂).elim 0 (fun i => (fNat i (eG.symm (pl.frob ^ (j + 1) * σ.1 * g)) : ℝ)))) =
              ((p.val : ℝ) ^ s₂.val)⁻¹ * ∑ g : pf.F_data.G, ∑ σ : pl.inertia,
                ((pieceAt m ⟨s₂.val - (j + 1), by omega⟩).elim 0 (fun i => (fNat i (eG.symm g) : ℝ)) *
                 (pieceAt m s₂).elim 0 (fun i => (fNat i (eG.symm (pl.frob ^ (j + 1) * σ.1 * g)) : ℝ))) := by
            simp_rw [← Finset.mul_sum]
          rw [hpull2]
          congr 1
          rw [← Equiv.sum_comp eG.toEquiv]
          refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun σ _ => ?_
          have hto : eG.toEquiv g₁ = eG g₁ := rfl
          rw [hord_cast, hord_cast, hto, eG.symm_apply_apply]
        · simp only [dite_eq_right hd, Finset.sum_const_zero]
      rw [hswap_R]
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      -- Reindex pairs `(s₁, s₂)` with `s₁ < s₂` ↔ `(j, s₂)` with `j ∈ range S_max` and `j + 1 ≤ s₂.val`!
      rw [Finset.sum_comm (s := Finset.univ (α := Fin (S_max + 1))),
        Finset.sum_comm (s := Finset.range S_max)]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      rw [← Finset.sum_filter]
      have hR_filt :
          (∑ x ∈ Finset.range S_max,
            if hd : x + 1 ≤ s₂.val then
              ((p.val : ℝ) ^ s₂.val)⁻¹ *
                ∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ σ : pl.inertia,
                  ordM m ⟨s₂.val - (x + 1), by omega⟩ g₁ *
                    ordM m s₂ (eG.symm (pl.frob ^ (x + 1) * σ.1 * eG g₁))
            else 0) =
          ∑ x ∈ (Finset.range S_max).filter (fun j => j + 1 ≤ s₂.val),
            if hd : x + 1 ≤ s₂.val then
              ((p.val : ℝ) ^ s₂.val)⁻¹ *
                ∑ g₁ : Gal(EM spec.base pf.M / ℚ), ∑ σ : pl.inertia,
                  ordM m ⟨s₂.val - (x + 1), by omega⟩ g₁ *
                    ordM m s₂ (eG.symm (pl.frob ^ (x + 1) * σ.1 * eG g₁))
            else 0 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
        have hlt : ¬ (j + 1 ≤ s₂.val) := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
        exact dite_eq_right hlt
      rw [hR_filt]
      refine Finset.sum_bij
        (fun s₁ hs₁ => s₂.val - s₁.val - 1)
        (fun s₁ hs₁ => by
          have hlt : s₁.val < s₂.val := Fin.lt_def.mp (Finset.mem_filter.mp hs₁).2
          have hs2 : s₂.val < S_max + 1 := s₂.isLt
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
        (fun s₁ hs₁ s₁' hs₁' hEq => by
          have h1 : s₁.val < s₂.val := Fin.lt_def.mp (Finset.mem_filter.mp hs₁).2
          have h2 : s₁'.val < s₂.val := Fin.lt_def.mp (Finset.mem_filter.mp hs₁').2
          exact Fin.ext (by omega))
        (fun j hj => by
          have hj_le : j + 1 ≤ s₂.val := (Finset.mem_filter.mp hj).2
          refine ⟨⟨s₂.val - (j + 1), by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp only; omega)⟩,
            by dsimp only; omega⟩)
        (fun s₁ hs₁ => by
          have hlt : s₁.val < s₂.val := Fin.lt_def.mp (Finset.mem_filter.mp hs₁).2
          have hd : s₂.val - s₁.val - 1 + 1 ≤ s₂.val := by omega
          rw [dite_eq_left hd]
          have hs1_eq : (⟨s₂.val - (s₂.val - s₁.val - 1 + 1), by omega⟩ : Fin (S_max + 1)) = s₁ :=
            Fin.ext (by dsimp only; omega)
          have hdiff_eq : s₂.val - s₁.val - 1 + 1 = s₂.val - s₁.val := by omega
          rw [hs1_eq, hdiff_eq])
    exact hrew_L

/-- Helper: transport `C_local_inner` across an equality of prime numbers. -/
private lemma C_local_inner_eq_of_eq (F : CyclotomicFieldData) {p₁ p₂ : ℕ} (hp : p₁ = p₂)
    (w₁ : F.PlaceIdx p₁) (w₂ : F.PlaceIdx p₂) (hw : (hp ▸ w₁ : F.PlaceIdx p₂) = w₂)
    (f₁ f₂ : F.G → ℝ → ℂ) :
    C_local_inner F p₁ w₁ f₁ f₂ = C_local_inner F p₂ w₂ f₁ f₂ := by
  subst hp; subst hw; rfl

/-- **Global Contact Identity (`sum_placeWeight_pairContactSum_eq_C_slot`)**:
summing `v.place.weight * (local period-folded pairContactSum at v)` over all places `v` above
any finite set of primes `S : Finset Nat.Primes` containing `pf.S_P` and all primes `p ≤ u_max / u_min`
equals **`NullProfiles.C_slot pf.F_data f`**! -/
theorem sum_placeWeight_pairContactSum_eq_C_slot {ι : Type} [Fintype ι] [DecidableEq ι]
    (pf : PresentedFrame spec)
    (part : SlotPartition ι)
    {u_min u_max : ℝ} (hu_min : 0 < u_min)
    (hbounds : ∀ i : ι, u_min ≤ (part.piece i).lo ∧ (part.piece i).hi ≤ u_max)
    (f : pf.F_data.G → ℝ → ℝ) (fNat : ι → Gal(EM spec.base pf.M / ℚ) → ℕ)
    (hf_on : ∀ i g, ∀ u ∈ (part.piece i : Set ℝ),
      f (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = (fNat i g : ℝ))
    (hf_out : ∀ g u, (∀ i, u ∉ (part.piece i : Set ℝ)) →
      f (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) u = 0)
    (S : Finset Nat.Primes)
    (hSP : pf.S_P ⊆ S)
    (hS_rat : ∀ p : Nat.Primes, (p.val : ℝ) ≤ u_max / u_min → p ∈ S)
    (D₀ : FinPlace (EM spec.base pf.M) → Band)
    (hD₀ : ∀ v ∈ S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
      Period v.resPrime (D₀ v))
    (hD₀_le : ∀ v ∈ S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
      (D₀ v).hi ≤ u_min)
    (K_p : FinPlace (EM spec.base pf.M) → ℕ) (S_max : FinPlace (EM spec.base pf.M) → ℕ)
    (D_k : ∀ v, Fin (K_p v) → Band)
    (pieceAt : ∀ v, Fin (K_p v) → Fin (S_max v + 1) → Option ι)
    (hD_disj : ∀ v ∈ S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
      Pairwise fun k₁ k₂ => Disjoint (D_k v k₁ : Set ℝ) (D_k v k₂ : Set ℝ))
    (hD_union : ∀ v ∈ S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
      (⋃ m : Fin (K_p v), (D_k v m : Set ℝ)) = (D₀ v : Set ℝ))
    (hgt_Smax : ∀ v ∈ S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
      ∀ (m : Fin (K_p v)) (s : ℕ), S_max v < s →
        ∀ u ∈ (D_k v m : Set ℝ), ∀ i : ι, (v.resPrime.val : ℝ) ^ s * u ∉ (part.piece i : Set ℝ))
    (hpieceAt : ∀ v ∈ S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
      ∀ (m : Fin (K_p v)) (s : Fin (S_max v + 1)),
        match pieceAt v m s with
        | some i => ∀ u ∈ (D_k v m : Set ℝ), (v.resPrime.val : ℝ) ^ s.val * u ∈ (part.piece i : Set ℝ)
        | none => ∀ u ∈ (D_k v m : Set ℝ), ∀ i : ι, (v.resPrime.val : ℝ) ^ s.val * u ∉ (part.piece i : Set ℝ))
    (instLO : ∀ v, LinearOrder (Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ))) :
    ∑ v ∈ S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
        v.place.weight *
          (∑ m : Fin (K_p v), (D_k v m).width *
            @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (instLO v)
              (reqOfProfile (pf := pf) v (pieceAt v) fNat m).slot
              (fun a => ((reqOfProfile (pf := pf) v (pieceAt v) fNat m).order a : ℝ))) =
      C_slot pf.F_data f := by
  let V := S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val)
  let fC : pf.F_data.G → ℝ → ℂ := fun g u => (f g u : ℂ)
  -- Step 1: Replace each local `v` term by `(C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v) fC fC).re`.
  have hloc : ∀ v ∈ V,
      (∑ m : Fin (K_p v), (D_k v m).width *
        @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (instLO v)
          (reqOfProfile (pf := pf) v (pieceAt v) fNat m).slot
          (fun a => ((reqOfProfile (pf := pf) v (pieceAt v) fNat m).order a : ℝ))) =
      (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v) fC fC).re := fun v hv => by
    let _ := instLO v
    exact sum_width_pairContactSum_eq_C_local pf v part hu_min hbounds (D₀ v) (hD₀ v hv)
      (hD₀_le v hv) (D_k v) (pieceAt v) (hD_disj v hv) (hD_union v hv)
      (hgt_Smax v hv) (hpieceAt v hv) f fNat hf_on hf_out
  rw [Finset.sum_congr rfl fun v hv => by rw [hloc v hv]]
  -- Step 2: Group the sum over `V` by prime `p ∈ S` and base place `w ∈ pPlaces (spec.base.K₀) p.val`
  -- using `sum_weight_V_fiber_comap`!
  have hgroup :
      (∑ v ∈ V, v.place.weight * (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v) fC fC).re) =
      ∑ p ∈ S, ∑ w : pf.F_data.PlaceIdx p.val,
        pf.F_data.placeWeight p.val w * (C_local_inner pf.F_data p.val w fC fC).re := by
    -- Rewrite LHS as sum over `p ∈ S` of sum over `v ∈ pPlaces (EM k M) p.val`
    have hdisj_p : (S : Set Nat.Primes).PairwiseDisjoint (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val) := by
      intro p₁ _ p₂ _ hne
      change Disjoint (pPlaces (EM spec.base pf.M) p₁.val) (pPlaces (EM spec.base pf.M) p₂.val)
      rw [Finset.disjoint_left]
      intro v h1 h2
      have hp1 : v.resPrime.val = p₁.val := mem_pPlaces.mp h1
      have hp2 : v.resPrime.val = p₂.val := mem_pPlaces.mp h2
      exact hne (Subtype.ext (hp1.symm.trans hp2))
    rw [Finset.sum_biUnion hdisj_p]
    refine Finset.sum_congr rfl fun p hp => ?_
    -- Split `v ∈ pPlaces (EM k M) p.val` by its restriction `v.comap (embE0ToEM k M) ∈ pPlaces (spec.base.K₀) p.val`!
    have hcomap_mem : ∀ v ∈ pPlaces (EM spec.base pf.M) p.val,
        v.comap (embK₀ToEM spec.base pf.M) ∈ pPlaces (spec.base.K₀) p.val := fun v hv =>
      mem_pPlaces.mpr ((congrArg Subtype.val (FinPlace.resPrime_comap (embK₀ToEM spec.base pf.M) v)).trans
        (mem_pPlaces.mp hv))
    have hpart_v :
        (∑ v ∈ pPlaces (EM spec.base pf.M) p.val,
          v.place.weight * (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v) fC fC).re) =
        ∑ w : ↥(pPlaces (spec.base.K₀) p.val),
          (∑ v ∈ (pPlaces (EM spec.base pf.M) p.val).filter (fun v => v.comap (embK₀ToEM spec.base pf.M) = w.1),
            v.place.weight) * (C_local_inner pf.F_data p.val w fC fC).re := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := pPlaces (EM spec.base pf.M) p.val)
        (t := pPlaces (spec.base.K₀) p.val) (g := fun v => v.comap (embK₀ToEM spec.base pf.M)) hcomap_mem]
      rw [← Finset.sum_attach (pPlaces (spec.base.K₀) p.val), ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvm : v ∈ pPlaces (EM spec.base pf.M) p.val := (Finset.mem_filter.mp hv).1
      have hvc : v.comap (embK₀ToEM spec.base pf.M) = w.1 := (Finset.mem_filter.mp hv).2
      have hpv : v.resPrime.val = p.val := mem_pPlaces.mp hvm
      have hpl_eq : C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v) fC fC =
          C_local_inner pf.F_data p.val w fC fC :=
        C_local_inner_eq_of_eq pf.F_data hpv (placeIdxOf pf v) w
          (Subtype.ext ((subst_subtype_val (P := fun q u => u ∈ pPlaces (spec.base.K₀) q) hpv (placeIdxOf pf v)).trans hvc))
          fC fC
      rw [hpl_eq]
    rw [hpart_v]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    -- Show fiber weight sum equals `w.1.place.weight` using `sum_weight_V_fiber_comap`!
    have hwp : w.1.resPrime = p := Subtype.ext (mem_pPlaces.mp w.2)
    have hwp_mem : w.1.resPrime ∈ S := by rw [hwp]; exact hp
    have hfib := sum_weight_V_fiber_comap spec.base pf.M S (w := w.1) hwp_mem
    rw [Finset.sum_coe_sort (S.biUnion fun q : Nat.Primes => pPlaces (EM spec.base pf.M) q.val)
      (fun v => if v.comap (embK₀ToEM spec.base pf.M) = w.1 then v.place.weight else 0),
      ← Finset.sum_filter] at hfib
    change _ = w.1.place.weight
    rw [← hfib]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion, mem_pPlaces]
    constructor
    · rintro ⟨hvp, hwc⟩
      exact ⟨⟨p, hp, hvp⟩, hwc⟩
    · rintro ⟨_, hwc⟩
      refine ⟨?_, hwc⟩
      have hres := congrArg (fun u : FinPlace (spec.base.K₀) => u.resPrime.val) hwc
      rw [FinPlace.resPrime_comap] at hres
      exact hres.trans (mem_pPlaces.mp w.2)
  rw [hgroup]
  -- Step 3: Show `C_slot pf.F_data f` equals the finite sum over `p ∈ S` (all primes outside `S` vanish!).
  let toNat : Nat.Primes → ℕ := fun p => p.val
  let SNat : Finset ℕ := S.image toNat
  have hvan_out : ∀ q : ℕ, q ∉ SNat →
      (if q.Prime then ∑ w : pf.F_data.PlaceIdx q,
          (pf.F_data.placeWeight q w : ℂ) * C_local_inner pf.F_data q w fC fC
        else 0) = 0 := by
    intro q hq
    by_cases hqp : q.Prime
    · rw [ite_eq_left hqp]
      let p : Nat.Primes := ⟨q, hqp⟩
      have hp_notS : p ∉ S := fun hpS => hq (Finset.mem_image.mpr ⟨p, hpS, rfl⟩)
      have hp_notSP : p ∉ pf.S_P := fun hpSP => hp_notS (hSP hpSP)
      have hp_gt : u_max / u_min < (q : ℝ) := lt_of_not_ge (fun hle => hp_notS (hS_rat p hle))
      -- `q` is unramified in `EM spec.base pf.M`, hence `q ≠ pf.M` and `q ∉ (baseFieldData spec.base).ramifiedPrimes`.
      have hq_not_discr : ¬ q ∣ (NumberField.discr (EM spec.base pf.M)).natAbs :=
        fun hd => hp_notSP (pf.hdiscr_mem p hd)
      have h_unram : ¬ (pf.M : ℤ) ∣ NumberField.discr (spec.base.K₀) :=
        (not_mem_ramifiedPrimes_iff spec.base pf.M pf.hM_prime).mp pf.hM_unram
      have hq_ne_M : q ≠ pf.M := by
        intro hEq; subst hEq
        apply hq_not_discr
        rw [natAbs_discr_EM spec.base pf.hM_prime h_unram]
        have hpos : 0 < (pf.M - 2) * Module.finrank ℚ (spec.base.K₀) := by
          have hM3 : 3 ≤ pf.M := by
            have := pf.hM_prime.two_le; have := pf.hM_odd; omega
          exact Nat.mul_pos (by omega) Module.finrank_pos
        exact dvd_mul_of_dvd_right (dvd_pow_self pf.M hpos.ne') _
      have hq_not_ram0 : q ∉ (baseFieldData spec.base).ramifiedPrimes := by
        intro hmem
        apply hq_not_discr
        rw [natAbs_discr_EM spec.base pf.hM_prime h_unram]
        have hdvd0 : q ∣ (NumberField.discr (spec.base.K₀)).natAbs := (Nat.mem_primeFactors.mp hmem).2.1
        have hM1 : 0 < pf.M - 1 := by have := pf.hM_prime.two_le; omega
        exact dvd_mul_of_dvd_left (hdvd0.trans (dvd_pow_self _ hM1.ne')) _
      refine Finset.sum_eq_zero fun w _ => ?_
      have hC0 : C_local_inner pf.F_data q w fC fC = 0 := by
        unfold C_local_inner
        -- Both the `j`-tsum (since `q^(j+1) ≥ q > u_max / u_min`) and the `contactWeight` sum (unramified!) vanish!
        have hK0 : ∀ (g₁ g₂ : pf.F_data.G) (j : ℕ), K_corr (fC g₁) (fC g₂) ((q : ℝ) ^ (j + 1)) = 0 := by
          intro g₁ g₂ j
          unfold K_corr fC
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
          by_cases hex : ∃ i : ι, u ∈ (part.piece i : Set ℝ)
          · obtain ⟨i, hi⟩ := hex
            have hu_lt : u < u_max := lt_of_lt_of_le hi.2 (hbounds i).2
            have hq_ge : (q : ℝ) ≤ (q : ℝ) ^ (j + 1) := by
              have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_lt.le
              simpa using pow_le_pow_right₀ hq1 (Nat.succ_pos j)
            have hdiv_lt : u / (q : ℝ) ^ (j + 1) < u_min := by
              have hq_pos : (0 : ℝ) < (q : ℝ) ^ (j + 1) := pow_pos (by exact_mod_cast hqp.pos) _
              rw [div_lt_iff₀ hq_pos]
              have h1 : u_max < (q : ℝ) * u_min := (div_lt_iff₀ hu_min).mp hp_gt
              have h2 : (q : ℝ) * u_min ≤ (q : ℝ) ^ (j + 1) * u_min :=
                mul_le_mul_of_nonneg_right hq_ge hu_min.le
              linarith
            have hnot_any : ∀ i' : ι, u / (q : ℝ) ^ (j + 1) ∉ (part.piece i' : Set ℝ) := fun i' hi' =>
              not_le.mpr hdiv_lt ((hbounds i').1.trans hi'.1)
            have hf1_0 : f g₁ (u / (q : ℝ) ^ (j + 1)) = 0 := by
              have := hf_out (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram |>.symm g₁) _ hnot_any
              simpa using this
            rw [hf1_0, Complex.ofReal_zero, zero_mul, zero_div]
          · push Not at hex
            have hf2_0 : f g₂ u = 0 := by
              have := hf_out (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram |>.symm g₂) u hex
              simpa using this
            rw [hf2_0, Complex.ofReal_zero, star_zero, mul_zero, zero_div]
        have hcw0 : ∀ σ : pf.F_data.G, (pf.F_data.place q w).contactWeight σ = 0 := by
          intro σ
          have hbot : (pf.F_data.place q w).inertia = ⊥ := by
            have hram : q ∉ pf.F_data.ramifiedPrimes := by
              change q ∉ insert pf.M (baseFieldData spec.base).ramifiedPrimes
              simp [hq_ne_M, hq_not_ram0]
            exact pf.F_data.unramified_outside q hram w
          by_cases h1 : σ = 1
          · exact (pf.F_data.place q w).contactWeight_outside σ (Or.inr h1)
          · exact (pf.F_data.place q w).contactWeight_outside σ (Or.inl (by rw [hbot]; exact h1))
        have ht1 : (∑' j : ℕ, ∑ g : pf.F_data.G, ∑ σ : (pf.F_data.place q w).inertia,
            (1 / 2 : ℂ) * (K_corr (fC g) (fC ((pf.F_data.place q w).frob ^ (j + 1) * σ.1 * g)) ((q : ℝ) ^ (j + 1)) +
              star (K_corr (fC g) (fC ((pf.F_data.place q w).frob ^ (j + 1) * σ.1 * g)) ((q : ℝ) ^ (j + 1))))) = 0 := by
          simp [hK0]
        have ht2 : (∑ σ : pf.F_data.G, ((pf.F_data.place q w).contactWeight σ : ℂ) *
            ∑ g : pf.F_data.G, K_corr (fC g) (fC (σ * g)) 1) = 0 := by
          simp [hcw0]
        rw [ht1, ht2, mul_zero, mul_zero, add_zero]
      rw [hC0, mul_zero]
    · exact ite_eq_right hqp
  unfold C_slot C_slot_inner
  rw [tsum_eq_sum hvan_out, Complex.re_sum]
  symm
  dsimp only [SNat]
  rw [Finset.sum_image (g := toNat) (fun _ _ _ _ h => Subtype.ext h)]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only [toNat]
  rw [ite_eq_left p.property, Complex.re_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end Section2

/-! ## Section 3 · `AdmissibleBlock` Family `frameBlocks`, `HalfMassStable`, and Local Volume Bridge -/

section Section3

variable {spec : TwoBandSpec}

/-! ### 3.1 Integral Flag Matrix, `frameBlocks`, Rank, Delta, and `HalfMassStable` -/

/-- Unimodular integer `2 × 2` flag matrix at `v : FinPlace (EM spec.base pf.M)`:
the integral matrix of `spec.placeFlag (v.comap (embK₀ToEM spec.base pf.M))` on `pf.V_set`, and `1` outside. -/
def flagMatZ (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) : Matrix (Fin 2) (Fin 2) ℤ :=
  if v ∈ pf.V_set then
    let Fl := spec.placeFlag (v.comap (embK₀ToEM spec.base pf.M))
    !![Fl.α 0, Fl.α 1; Fl.β 0, Fl.β 1]
  else 1

lemma flagMatZ_det (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    (flagMatZ pf v).det = 1 := by
  unfold flagMatZ
  split_ifs
  · rw [Matrix.det_fin_two]
    exact (spec.placeFlag (v.comap (embK₀ToEM spec.base pf.M))).det_eq
  · exact Matrix.det_one

/-- Integral `2 × 2` flag basis over `𝓞 (EM spec.base pf.M)` at `v`. -/
def flagMatInt (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    Fin 2 → Fin 2 → 𝓞 (EM spec.base pf.M) :=
  fun i j => (flagMatZ pf v i j : 𝓞 (EM spec.base pf.M))

lemma flagMatInt_coe_eq_flagMatEM (pf : PresentedFrame spec) {v : FinPlace (EM spec.base pf.M)}
    (hv : v ∈ pf.V_set) (i j : Fin 2) :
    (flagMatInt pf v i j : EM spec.base pf.M) = flagMatEM spec pf.M v i j := by
  unfold flagMatInt flagMatZ flagMatEM UnimodFlag.toMatrix
  rw [ite_eq_left hv]
  fin_cases i <;> fin_cases j <;> simp

lemma flagMatZ_map_eq_flagMatEM (pf : PresentedFrame spec) {v : FinPlace (EM spec.base pf.M)}
    (hv : v ∈ pf.V_set) :
    (flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)) = flagMatEM spec pf.M v := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply]
  simpa [flagMatInt] using flagMatInt_coe_eq_flagMatEM pf hv i j

lemma symFlagMatrixInt_coe_eq_symMatrix {E : Type} [Field E] [NumberField E]
    (N : ℕ) (A : Fin 2 → Fin 2 → 𝓞 E) (k₁ j₁ : Fin (N + 1)) :
    (symFlagMatrixInt N A k₁ j₁ : E) =
      symMatrix N (Matrix.of fun i j => (A i j : E)) k₁ j₁ := by
  have h1 := gal_symFlagMatrixInt N (1 : Gal(E/ℚ)) A k₁ j₁
  simp only [AlgEquiv.one_apply] at h1
  rw [h1]
  have hgal : ∀ u : Fin 2 → E, galVec (1 : Gal(E/ℚ)) u = u := fun u => by
    funext l; simp [galVec]
  rw [hgal, hgal]
  exact symMonomial_eq_symMatrix N (Matrix.of fun i j => (A i j : E)) k₁ j₁

lemma symFlagMatrixInt_flagMatInt_coe (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M))
    (k₁ j₁ : Fin (2 * pf.m + 1)) :
    (symFlagMatrixInt (2 * pf.m) (flagMatInt pf v) k₁ j₁ : EM spec.base pf.M) =
      symMatrix (2 * pf.m) ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M))) k₁ j₁ := by
  rw [symFlagMatrixInt_coe_eq_symMatrix]
  congr 1

/-- Symmetric-power `SymBlockData` on `EM spec.base pf.M` for a `FrameSlotPartition pf`. -/
def frameSymData {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) :
    SymBlockData (EM spec.base pf.M) (Fin fsp.N_part) (2 * pf.m) where
  S_flag := pf.V_set
  flagBasis := flagMatInt pf
  flagBasis_unitDet v _ := by
    have hdet : flagMatInt pf v 0 0 * flagMatInt pf v 1 1 -
        flagMatInt pf v 0 1 * flagMatInt pf v 1 0 = 1 := by
      have h1 : (flagMatZ pf v).det = 1 := flagMatZ_det pf v
      rw [Matrix.det_fin_two] at h1
      dsimp only [flagMatInt]
      rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, h1, Int.cast_one]
    rw [hdet]
    exact isUnit_one
  w_flag v := if v ∈ pf.V_set then spec.placeWeight (v.comap (embK₀ToEM spec.base pf.M)) else 0
  w_flag_nonneg v := by
    split_ifs
    · exact spec.hplaceWeight_nonneg _
    · exact le_rfl
  w_flag_zero_outside v hv := ite_eq_right hv
  partition := fsp.part
  a i _ := fsp.aNat i
  slotBasis _ g := (markMatEM spec pf.M).map g⁻¹.toRingHom
  slotBasis_det_ne_zero _ g := by
    have hdet : ((markMatEM spec pf.M).map g⁻¹.toRingHom).det = 1 := by
      change (g⁻¹.toRingHom.mapMatrix (markMatEM spec pf.M)).det = 1
      rw [← RingHom.map_det g⁻¹.toRingHom, markMatEM_det, map_one]
    rw [Matrix.det_fin_two] at hdet
    rw [hdet]
    exact one_ne_zero
  b i _ := pf.m * (2 * fsp.tNat i - fsp.aNat i)

lemma frameSymData_slotBasis_eq_P_cls {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) (c₀ : Fin pf.q.N) :
    (frameSymData fsp).slotBasis i g =
      pf.P_cls (pf.c.cls (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g, c₀)) := by
  rw [pf.hP_cls_eq]
  simp only [MulEquiv.symm_apply_apply, frameSymData]
  rfl

/-- Scalar `ScalarBlockData` on `EM spec.base pf.M` for a scalar block `h : pf.pres.ιH`. -/
def frameScData {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) (h : pf.pres.ιH) :
    ScalarBlockData (EM spec.base pf.M) (Fin fsp.N_part) where
  partition := fsp.part
  q i g := fsp.qScNat i g h
  r_lead _ _ := 1
  r_lead_ne_zero _ _ _ := one_ne_zero

/-- The symmetric `AdmissibleBlock` (`rank = 2 * pf.m + 1` definitionally). -/
abbrev frameSymBlock {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) :
    AdmissibleBlock (EM spec.base pf.M) (Fin fsp.N_part) :=
  .sym (2 * pf.m) (frameSymData fsp)

/-- The `h`-th scalar `AdmissibleBlock` (`rank = 1` definitionally). -/
abbrev frameScBlock {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) (h : pf.pres.ιH) :
    AdmissibleBlock (EM spec.base pf.M) (Fin fsp.N_part) :=
  .scalar (frameScData fsp h)

/-- The complete family of `AdmissibleBlock`s ordered by `pf.mfr.blockEquiv`. -/
def frameBlocks {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) :
    Fin (1 + Fintype.card pf.pres.ιH) → AdmissibleBlock (EM spec.base pf.M) (Fin fsp.N_part) :=
  fun blk =>
    match pf.mfr.blockEquiv blk with
    | none => frameSymBlock fsp
    | some h => frameScBlock fsp h

lemma frameBlocks_sym {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) :
    frameBlocks fsp (pf.mfr.blockEquiv.symm none) = frameSymBlock fsp := by
  unfold frameBlocks; simp

lemma frameBlocks_sc {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) (h : pf.pres.ιH) :
    frameBlocks fsp (pf.mfr.blockEquiv.symm (some h)) = frameScBlock fsp h := by
  unfold frameBlocks; simp

lemma frameBlocks_partition {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (blk : Fin (1 + Fintype.card pf.pres.ιH)) :
    (frameBlocks fsp blk).partition = fsp.part := by
  unfold frameBlocks
  cases pf.mfr.blockEquiv blk <;> rfl

lemma frameSymBlock_flagMatrix {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) :
    (frameSymBlock fsp).flagMatrix v =
      (if v ∈ pf.V_set then symFlagMatrixInt (2 * pf.m) (flagMatInt pf v) else 1) := rfl

lemma frameSymBlock_flagMatrix_coe {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M)) :
    ((frameSymBlock fsp).flagMatrix v).map
        (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) =
      symMatrix (2 * pf.m) ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M))) := by
  rw [frameSymBlock_flagMatrix]
  by_cases hv : v ∈ pf.V_set
  · rw [ite_eq_left hv]
    apply Matrix.ext
    intro k₁ j₁
    exact symFlagMatrixInt_flagMatInt_coe pf v k₁ j₁
  · rw [ite_eq_right hv]
    have hZ : flagMatZ pf v = 1 := ite_eq_right hv
    rw [hZ, Matrix.map_one (Int.castRingHom (EM spec.base pf.M)) (map_zero _) (map_one _), symMatrix_one]
    exact Matrix.map_one (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) (map_zero _) (map_one _)

/-- Rank compatibility: `(frameBlocks fsp blk).rank = SymTransferInputs.rank (2 * pf.m) (pf.mfr.blockEquiv blk)`. -/
theorem frameBlocks_rank {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (blk : Fin (1 + Fintype.card pf.pres.ιH)) :
    ((frameBlocks fsp blk).rank : ℝ) =
      SymTransferInputs.rank (2 * pf.m) (pf.mfr.blockEquiv blk) := by
  unfold frameBlocks
  cases h : pf.mfr.blockEquiv blk with
  | none =>
    simp [AdmissibleBlock.rank, SymTransferInputs.rank, symRank]
  | some h₀ =>
    simp [AdmissibleBlock.rank, SymTransferInputs.rank]

/-- Exact tap-depth saving compatibility:
`(frameBlocks fsp blk).delta = pf.X.delta (pf.mfr.blockEquiv blk)`. -/
theorem frameBlocks_delta {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (blk : Fin (1 + Fintype.card pf.pres.ιH)) :
    (frameBlocks fsp blk).delta = pf.X.delta (pf.mfr.blockEquiv blk) := by
  have he_card : Fintype.card pf.F_data.G = Module.finrank ℚ (EM spec.base pf.M) :=
    card_F_G_eq_finrank_EM spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  have hgal_card : Fintype.card Gal(EM spec.base pf.M / ℚ) = Module.finrank ℚ (EM spec.base pf.M) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have he_ne : (Module.finrank ℚ (EM spec.base pf.M) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  unfold frameBlocks
  cases hb : pf.mfr.blockEquiv blk with
  | none =>
    change (frameSymData fsp).delta = pf.X.Δ_sym
    rw [pf.hX_Δ_sym]
    unfold SymBlockData.delta RankTwoBlockData.delta' profileR
    dsimp only [frameSymData]
    -- Combine `R(b)/e + (2m) R(a)/(2e) = (2m) ∑ i, tNat i * width i`
    have hsum_comb :
        (∑ i : Fin fsp.N_part, ∑ _g : Gal(EM spec.base pf.M / ℚ),
            ((pf.m * (2 * fsp.tNat i - fsp.aNat i) : ℕ) : ℝ) * (fsp.part.piece i).width) /
          (Module.finrank ℚ (EM spec.base pf.M) : ℝ) +
        ((2 * pf.m : ℕ) : ℝ) *
          ((∑ i : Fin fsp.N_part, ∑ _g : Gal(EM spec.base pf.M / ℚ),
              (fsp.aNat i : ℝ) * (fsp.part.piece i).width) /
            (2 * (Module.finrank ℚ (EM spec.base pf.M) : ℝ))) =
        (2 * pf.m : ℝ) * ∑ i : Fin fsp.N_part, (fsp.tNat i : ℝ) * (fsp.part.piece i).width := by
      have h1 : ∀ f : Fin fsp.N_part → ℝ,
          (∑ i : Fin fsp.N_part, ∑ _g : Gal(EM spec.base pf.M / ℚ), f i * (fsp.part.piece i).width) =
            (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * ∑ i : Fin fsp.N_part, f i * (fsp.part.piece i).width := fun f => by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hgal_card, ← Finset.mul_sum]
      rw [h1 (fun i => ((pf.m * (2 * fsp.tNat i - fsp.aNat i) : ℕ) : ℝ)),
        h1 (fun i => (fsp.aNat i : ℝ)),
        mul_div_cancel_left₀ _ he_ne,
        show (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * (∑ i : Fin fsp.N_part, (fsp.aNat i : ℝ) * (fsp.part.piece i).width) /
            (2 * (Module.finrank ℚ (EM spec.base pf.M) : ℝ)) =
          (∑ i : Fin fsp.N_part, (fsp.aNat i : ℝ) * (fsp.part.piece i).width) / 2 by
          field_simp]
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle : fsp.aNat i ≤ 2 * fsp.tNat i := fsp.haNat_le_2t i
      have hsub : ((2 * fsp.tNat i - fsp.aNat i : ℕ) : ℝ) = 2 * (fsp.tNat i : ℝ) - (fsp.aNat i : ℝ) := by
        rw [Nat.cast_sub hle]; push_cast; rfl
      push_cast
      rw [hsub]
      ring
    rw [hsum_comb]
    congr 1
    -- Match `∑ i, tNat i * width i = (R_int (traceStep ...)).re`
    have hR_t : (R_int (fun u => (SymPresentationResult.traceStep pf.q.core pf.q.trace u : ℂ))).re =
        ∑ i : Fin fsp.N_part, (fsp.tNat i : ℝ) * (fsp.part.piece i).width := by
      have hstep_eq : (fun u : ℝ => (SymPresentationResult.traceStep pf.q.core pf.q.trace u : ℂ)) =
          fun u : ℝ => ∑ i : Fin fsp.N_part,
            Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.tNat i : ℂ)) u := by
        ext u
        have ht_tr : (SymPresentationResult.traceStep pf.q.core pf.q.trace u : ℂ) = ((pf.q.t u : ℝ) : ℂ) := by
          congr 1; exact congrFun pf.q.trace_eq u
        rw [ht_tr]
        by_cases hex : ∃ i : Fin fsp.N_part, u ∈ (fsp.part.piece i : Set ℝ)
        · obtain ⟨i₀, hi₀⟩ := hex
          rw [fsp.ht_on i₀ u hi₀, Finset.sum_eq_single i₀]
          · rw [Set.indicator_of_mem hi₀]; simp
          · intro i _ hne
            have hnot : u ∉ (fsp.part.piece i : Set ℝ) :=
              Set.disjoint_left.mp (fsp.part.disjoint_coe hne.symm) hi₀
            rw [Set.indicator_of_notMem hnot]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · push Not at hex
          rw [fsp.ht_out u hex, Nat.cast_zero, Complex.ofReal_zero]
          symm
          refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hex i) _
      rw [hstep_eq]
      have hR_sum : ∀ S : Finset (Fin fsp.N_part),
          (R_int (fun u : ℝ => ∑ i ∈ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.tNat i : ℂ)) u)).re =
            ∑ i ∈ S, (fsp.tNat i : ℝ) * (fsp.part.piece i).width := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, R_int, zero_div, MeasureTheory.integral_zero, Complex.zero_re]
        | insert i₀ S hi₀ ih =>
          have hfn : (fun u : ℝ => ∑ i ∈ insert i₀ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.tNat i : ℂ)) u) =
              (fun u : ℝ => Set.indicator (fsp.part.piece i₀ : Set ℝ) (fun _ => (fsp.tNat i₀ : ℂ)) u +
                ∑ i ∈ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.tNat i : ℂ)) u) := by
            ext u; exact Finset.sum_insert hi₀
          have hsp1 : IsStepProfile (fun u : ℝ => Set.indicator (fsp.part.piece i₀ : Set ℝ) (fun _ => (fsp.tNat i₀ : ℂ)) u) :=
            Band.coe_eq (fsp.part.piece i₀) ▸
              IsStepProfile.indicator_Ico (fsp.part.piece i₀).pos (fsp.part.piece i₀).lt (fsp.tNat i₀ : ℂ)
          have hsp2 : IsStepProfile (fun u : ℝ => ∑ i ∈ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.tNat i : ℂ)) u) :=
            IsStepProfile.finset_sum S fun i _ =>
              Band.coe_eq (fsp.part.piece i) ▸
                IsStepProfile.indicator_Ico (fsp.part.piece i).pos (fsp.part.piece i).lt (fsp.tNat i : ℂ)
          rw [hfn, ← H_mellin_one, H_mellin_add hsp1 hsp2 1, H_mellin_one, H_mellin_one,
            Complex.add_re, ih, Finset.sum_insert hi₀]
          congr 1
          rw [← H_mellin_one, Band.coe_eq, H_mellin_indicator_Ico (fsp.part.piece i₀).pos (fsp.part.piece i₀).lt _ 1]
          simp [Band.width, one_div, Complex.cpow_neg_one]
      exact hR_sum Finset.univ
    rw [hR_t]
  | some h₀ =>
    change (frameScData fsp h₀).delta = pf.X.R_sc h₀ / (Fintype.card pf.F_data.G : ℝ)
    rw [pf.hX_R_sc h₀, he_card]
    unfold ScalarBlockData.delta profileR
    dsimp only [frameScData]
    congr 1
    rw [R_slot_eq_sum_width fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
      (pf.pres.q_sc h₀) (fun i g => (fsp.qScNat i g h₀ : ℝ)) fsp.hdisj
      (fun i g u hu => fsp.hqSc_on i g h₀ u hu) (fun g u hu => fsp.hqSc_out g h₀ u hu)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, mul_comm]

/-- Half-mass stability for EVERY block of `frameBlocks fsp` directly from `spec.halfMassStable`. -/
theorem frameBlocks_isStable {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (blk : Fin (1 + Fintype.card pf.pres.ιH)) :
    (frameBlocks fsp blk).IsStable := by
  unfold frameBlocks
  cases pf.mfr.blockEquiv blk with
  | some _ => trivial
  | none =>
    change (frameSymData fsp).toRankTwoBlockData.HalfMassStable
    intro z hz
    -- Rewrite `totalFlagWeight` as `∑ᶠ w : FinPlace spec.base.K₀, w.place.weight * spec.placeWeight w`.
    have htotal_eq : (frameSymData fsp).toRankTwoBlockData.totalFlagWeight =
        ∑ᶠ w : FinPlace spec.base.K₀, w.place.weight * spec.placeWeight w := by
      unfold RankTwoBlockData.totalFlagWeight
      dsimp only [frameSymData]
      symm
      rw [show (∑ v ∈ pf.V_set, v.place.weight *
            if v ∈ pf.V_set then spec.placeWeight (v.comap (embK₀ToEM spec.base pf.M)) else 0) =
          ∑ v : ↥pf.V_set, v.1.place.weight * spec.placeWeight (v.1.comap (embK₀ToEM spec.base pf.M)) by
        rw [Finset.sum_coe_sort pf.V_set (fun v => v.place.weight * spec.placeWeight (v.comap (embK₀ToEM spec.base pf.M)))]
        exact Finset.sum_congr rfl fun v hv => by rw [ite_eq_left hv]]
      refine sum_over_places (fun v : ↥pf.V_set => v.1.comap (embK₀ToEM spec.base pf.M))
        (fun w => w.place.weight) spec.placeWeight (fun v => v.1.place.weight) fun w hw => ?_
      have hw_mem : w.resPrime ∈ pf.S_P := by
        apply pf.hbad_sub
        by_contra hnot
        exact hw (spec.hplaceWeight_outside w hnot)
      rw [Finset.sum_coe_sort pf.V_set
        (fun v => if v.comap (embK₀ToEM spec.base pf.M) = w then v.place.weight else 0),
        pf.hV_set, ← Finset.sum_coe_sort]
      exact sum_weight_V_fiber_comap spec.base pf.M pf.S_P hw_mem
    -- Bound the mark-mass term of `lineMass` by `spec.bands.markMass`.
    have hmark_le :
        profileR fsp.part
            (fun i g => if Submodule.span (EM spec.base pf.M) {(frameSymData fsp).slotBasis i g 0} =
                Submodule.span (EM spec.base pf.M) {z} then (fsp.aNat i : ℝ) else 0) /
          (Module.finrank ℚ (EM spec.base pf.M) : ℝ) ≤
        spec.bands.markMass := by
      have hgal_card : Fintype.card Gal(EM spec.base pf.M / ℚ) = Module.finrank ℚ (EM spec.base pf.M) := by
        rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
      have he_pos : (0 : ℝ) < (Module.finrank ℚ (EM spec.base pf.M) : ℝ) :=
        Nat.cast_pos.mpr Module.finrank_pos
      have hle_full : profileR fsp.part
            (fun i g => if Submodule.span (EM spec.base pf.M) {(frameSymData fsp).slotBasis i g 0} =
                Submodule.span (EM spec.base pf.M) {z} then (fsp.aNat i : ℝ) else 0) ≤
          profileR (E := EM spec.base pf.M) fsp.part (fun i _ => (fsp.aNat i : ℝ)) := by
        unfold profileR
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun g _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (fsp.part.piece i).width_pos.le
        dsimp only
        split_ifs
        · exact le_rfl
        · exact Nat.cast_nonneg _
      have hfull_eq : profileR (E := EM spec.base pf.M) fsp.part (fun i _ => (fsp.aNat i : ℝ)) /
            (Module.finrank ℚ (EM spec.base pf.M) : ℝ) =
          spec.bands.markMass := by
        unfold profileR
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hgal_card, ← Finset.mul_sum]
        rw [mul_div_cancel_left₀ _ he_pos.ne']
        have hRa : (R_int (fun u => (spec.bands.aProfile u : ℂ))).re =
            ∑ i : Fin fsp.N_part, (fsp.aNat i : ℝ) * (fsp.part.piece i).width := by
          have hstep_eq : (fun u : ℝ => (spec.bands.aProfile u : ℂ)) =
              fun u : ℝ => ∑ i : Fin fsp.N_part,
                Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.aNat i : ℂ)) u := by
            ext u
            by_cases hex : ∃ i : Fin fsp.N_part, u ∈ (fsp.part.piece i : Set ℝ)
            · obtain ⟨i₀, hi₀⟩ := hex
              rw [fsp.ha_on i₀ u hi₀, Finset.sum_eq_single i₀]
              · rw [Set.indicator_of_mem hi₀]; simp
              · intro i _ hne
                rw [Set.indicator_of_notMem (Set.disjoint_left.mp (fsp.part.disjoint_coe hne.symm) hi₀)]
              · intro h; exact absurd (Finset.mem_univ i₀) h
            · push Not at hex
              rw [fsp.ha_out u hex, Complex.ofReal_zero]
              symm
              exact Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hex i) _
          rw [hstep_eq]
          have hR_sum : ∀ S : Finset (Fin fsp.N_part),
              (R_int (fun u : ℝ => ∑ i ∈ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.aNat i : ℂ)) u)).re =
                ∑ i ∈ S, (fsp.aNat i : ℝ) * (fsp.part.piece i).width := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp only [Finset.sum_empty, R_int, zero_div, MeasureTheory.integral_zero, Complex.zero_re]
            | insert i₀ S hi₀ ih =>
              have hfn : (fun u : ℝ => ∑ i ∈ insert i₀ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.aNat i : ℂ)) u) =
                  (fun u : ℝ => Set.indicator (fsp.part.piece i₀ : Set ℝ) (fun _ => (fsp.aNat i₀ : ℂ)) u +
                    ∑ i ∈ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.aNat i : ℂ)) u) := by
                ext u; exact Finset.sum_insert hi₀
              have hsp1 : IsStepProfile (fun u : ℝ => Set.indicator (fsp.part.piece i₀ : Set ℝ) (fun _ => (fsp.aNat i₀ : ℂ)) u) :=
                Band.coe_eq (fsp.part.piece i₀) ▸
                  IsStepProfile.indicator_Ico (fsp.part.piece i₀).pos (fsp.part.piece i₀).lt (fsp.aNat i₀ : ℂ)
              have hsp2 : IsStepProfile (fun u : ℝ => ∑ i ∈ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.aNat i : ℂ)) u) :=
                IsStepProfile.finset_sum S fun i _ =>
                  Band.coe_eq (fsp.part.piece i) ▸
                    IsStepProfile.indicator_Ico (fsp.part.piece i).pos (fsp.part.piece i).lt (fsp.aNat i : ℂ)
              rw [hfn, ← H_mellin_one, H_mellin_add hsp1 hsp2 1, H_mellin_one, H_mellin_one,
                Complex.add_re, ih, Finset.sum_insert hi₀]
              congr 1
              rw [← H_mellin_one, Band.coe_eq, H_mellin_indicator_Ico (fsp.part.piece i₀).pos (fsp.part.piece i₀).lt _ 1]
              simp [Band.width, one_div, Complex.cpow_neg_one]
          exact hR_sum Finset.univ
        rw [← hRa, spec.bands.R_int_aProfile_eq_markMass]
      exact (div_le_div_of_nonneg_right hle_full he_pos.le).trans_eq hfull_eq
    have hdelta'_nn : 0 ≤ (frameSymData fsp).toRankTwoBlockData.delta' :=
      (frameSymData fsp).toRankTwoBlockData.delta'_nonneg
    unfold RankTwoBlockData.lineMass
    -- Split on whether any weighted flag `v₁ ∈ pf.V_set` generates the line `Submodule.span E {z}`.
    by_cases hex : ∃ v₁ ∈ pf.V_set,
        Submodule.span (EM spec.base pf.M) {(frameSymData fsp).toRankTwoBlockData.flagRow v₁ 0} =
          Submodule.span (EM spec.base pf.M) {z}
    · obtain ⟨v₁, hv₁, hv₁_span⟩ := hex
      let Fl₁ := spec.placeFlag (v₁.comap (embK₀ToEM spec.base pf.M))
      let z₀ : Fin 2 → spec.base.K₀ := Fl₁.alphaK spec.base.K₀
      have hz₀_ne : z₀ ≠ 0 := Fl₁.alphaK_ne_zero spec.base.K₀
      have hflag_le :
          (∑ v ∈ pf.V_set.filter (fun v =>
              Submodule.span (EM spec.base pf.M) {(frameSymData fsp).toRankTwoBlockData.flagRow v 0} =
                Submodule.span (EM spec.base pf.M) {z}),
            v.place.weight * (frameSymData fsp).toRankTwoBlockData.w_flag v) ≤
          ∑ᶠ w : FinPlace spec.base.K₀,
            if (spec.placeFlag w).cross z₀ = 0 then w.place.weight * spec.placeWeight w else 0 := by
        have hpull :
            (∑ v ∈ pf.V_set.filter (fun v =>
                Submodule.span (EM spec.base pf.M) {(frameSymData fsp).toRankTwoBlockData.flagRow v 0} =
                  Submodule.span (EM spec.base pf.M) {z}),
              v.place.weight * (frameSymData fsp).toRankTwoBlockData.w_flag v) ≤
            ∑ v : ↥pf.V_set,
              v.1.place.weight *
                (if (spec.placeFlag (v.1.comap (embK₀ToEM spec.base pf.M))).cross z₀ = 0 then
                  spec.placeWeight (v.1.comap (embK₀ToEM spec.base pf.M)) else 0) := by
          rw [Finset.sum_coe_sort pf.V_set
            (fun v => v.place.weight * (if (spec.placeFlag (v.comap (embK₀ToEM spec.base pf.M))).cross z₀ = 0 then
              spec.placeWeight (v.comap (embK₀ToEM spec.base pf.M)) else 0)), Finset.sum_filter]
          refine Finset.sum_le_sum fun v hv => ?_
          by_cases hsp : Submodule.span (EM spec.base pf.M) {(frameSymData fsp).toRankTwoBlockData.flagRow v 0} =
              Submodule.span (EM spec.base pf.M) {z}
          · rw [ite_eq_left hsp]
            have hcross0 : (spec.placeFlag (v.comap (embK₀ToEM spec.base pf.M))).cross z₀ = 0 := by
              have hmem : (frameSymData fsp).toRankTwoBlockData.flagRow v₁ 0 ∈
                  Submodule.span (EM spec.base pf.M) {(frameSymData fsp).toRankTwoBlockData.flagRow v 0} := by
                rw [hsp, ← hv₁_span]; exact Submodule.subset_span (Set.mem_singleton _)
              rw [Submodule.mem_span_singleton] at hmem
              obtain ⟨c, hc⟩ := hmem
              have hc0 : c * (spec.placeFlag (v.comap (embK₀ToEM spec.base pf.M))).α 0 = (Fl₁.α 0 : EM spec.base pf.M) := by
                have := congrFun hc 0
                simpa [RankTwoBlockData.flagRow, frameSymData, flagMatInt, flagMatZ, hv, hv₁, Fl₁] using this
              have hc1 : c * (spec.placeFlag (v.comap (embK₀ToEM spec.base pf.M))).α 1 = (Fl₁.α 1 : EM spec.base pf.M) := by
                have := congrFun hc 1
                simpa [RankTwoBlockData.flagRow, frameSymData, flagMatInt, flagMatZ, hv, hv₁, Fl₁] using this
              apply (embK₀ToEM spec.base pf.M).injective
              rw [map_zero]
              change embK₀ToEM spec.base pf.M ((spec.placeFlag (v.comap (embK₀ToEM spec.base pf.M))).α 0 * (Fl₁.α 1 : spec.base.K₀) -
                (spec.placeFlag (v.comap (embK₀ToEM spec.base pf.M))).α 1 * (Fl₁.α 0 : spec.base.K₀)) = 0
              rw [map_sub, map_mul, map_mul, map_intCast, map_intCast, map_intCast, map_intCast,
                ← hc0, ← hc1]
              ring
            rw [ite_eq_left hcross0]
            dsimp only [frameSymData]
            rw [ite_eq_left hv]
          · rw [ite_eq_right hsp]
            refine mul_nonneg v.place.weight_pos.le ?_
            split_ifs
            · exact spec.hplaceWeight_nonneg _
            · exact le_rfl
        refine hpull.trans_eq ?_
        symm
        have hrew : (∑ᶠ w : FinPlace spec.base.K₀,
              if (spec.placeFlag w).cross z₀ = 0 then w.place.weight * spec.placeWeight w else 0) =
            ∑ᶠ w : FinPlace spec.base.K₀,
              w.place.weight * (if (spec.placeFlag w).cross z₀ = 0 then spec.placeWeight w else 0) := by
          congr 1; ext w; split_ifs <;> ring
        rw [hrew]
        refine sum_over_places (fun v : ↥pf.V_set => v.1.comap (embK₀ToEM spec.base pf.M))
          (fun w => w.place.weight)
          (fun w => if (spec.placeFlag w).cross z₀ = 0 then spec.placeWeight w else 0)
          (fun v => v.1.place.weight) fun w hw => ?_
        have hw_mem : w.resPrime ∈ pf.S_P := by
          apply pf.hbad_sub
          by_contra hnot
          apply hw
          split_ifs
          · exact spec.hplaceWeight_outside w hnot
          · rfl
        rw [Finset.sum_coe_sort pf.V_set
          (fun v => if v.comap (embK₀ToEM spec.base pf.M) = w then v.place.weight else 0),
          pf.hV_set, ← Finset.sum_coe_sort]
        exact sum_weight_V_fiber_comap spec.base pf.M pf.S_P hw_mem
      have hstab := spec.halfMassStable z₀ hz₀_ne
      change (∑ v ∈ pf.V_set.filter (fun v =>
            Submodule.span (EM spec.base pf.M) {(frameSymData fsp).toRankTwoBlockData.flagRow v 0} =
              Submodule.span (EM spec.base pf.M) {z}),
          v.place.weight * (frameSymData fsp).toRankTwoBlockData.w_flag v) +
        (profileR fsp.part fun i g =>
          if Submodule.span (EM spec.base pf.M) {(frameSymData fsp).toRankTwoBlockData.slotBasis i g 0} =
            Submodule.span (EM spec.base pf.M) {z} then (fsp.aNat i : ℝ) else 0) /
          (Module.finrank ℚ (EM spec.base pf.M) : ℝ) ≤
        (frameSymData fsp).toRankTwoBlockData.totalFlagWeight / 2 +
          (frameSymData fsp).toRankTwoBlockData.delta'
      linarith
    · -- No flag in `pf.V_set` lies on `span {z}`, so the flag term is `0`!
      push Not at hex
      have hflag0 : (∑ v ∈ pf.V_set.filter (fun v =>
            Submodule.span (EM spec.base pf.M) {(frameSymData fsp).toRankTwoBlockData.flagRow v 0} =
              Submodule.span (EM spec.base pf.M) {z}),
          v.place.weight * (frameSymData fsp).toRankTwoBlockData.w_flag v) = 0 := by
        rw [Finset.filter_eq_empty_iff.mpr hex, Finset.sum_empty]
      have hmark_half := spec.markMass_le_half_totalFlagWeight
      change (∑ v ∈ pf.V_set.filter (fun v =>
            Submodule.span (EM spec.base pf.M) {(frameSymData fsp).toRankTwoBlockData.flagRow v 0} =
              Submodule.span (EM spec.base pf.M) {z}),
          v.place.weight * (frameSymData fsp).toRankTwoBlockData.w_flag v) +
        (profileR fsp.part fun i g =>
          if Submodule.span (EM spec.base pf.M) {(frameSymData fsp).toRankTwoBlockData.slotBasis i g 0} =
            Submodule.span (EM spec.base pf.M) {z} then (fsp.aNat i : ℝ) else 0) /
          (Module.finrank ℚ (EM spec.base pf.M) : ℝ) ≤
        (frameSymData fsp).toRankTwoBlockData.totalFlagWeight / 2 +
          (frameSymData fsp).toRankTwoBlockData.delta'
      linarith

/-! ### 3.2 `logHaar` Conversion, `C_p0` Period Folding, and Global Integer Clearing -/

/-- Exact conversion between `logHaar` integrals of `g u * u⁻¹` on a `Band` and Lebesgue interval
integrals `∫ u in D.lo..D.hi, g u / u²`. -/
lemma setIntegral_band_inv_logHaar (D : Band) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc D.lo D.hi)) :
    IntegrableOn (fun u : ℝ => g u * u⁻¹) (D : Set ℝ) logHaar ∧
    (∫ u in (D : Set ℝ), g u * u⁻¹ ∂logHaar) = ∫ u in D.lo..D.hi, g u / u ^ 2 := by
  have hD_hi : 0 < D.hi := D.pos.trans D.lt
  have hlog_le : Real.log D.lo ≤ Real.log D.hi := Real.log_le_log D.pos D.lt.le
  have hpre : Real.exp ⁻¹' (D : Set ℝ) = Set.Ico (Real.log D.lo) (Real.log D.hi) := by
    ext x
    simp only [Set.mem_preimage, Band.coe_eq, Set.mem_Ico]
    rw [Real.log_le_iff_le_exp D.pos, Real.lt_log_iff_exp_lt hD_hi]
  have hcont_exp : ContinuousOn (fun x : ℝ => g (Real.exp x) * (Real.exp x)⁻¹)
      (Set.Icc (Real.log D.lo) (Real.log D.hi)) := by
    have hcomp : ContinuousOn (fun x : ℝ => g (Real.exp x)) (Set.Icc (Real.log D.lo) (Real.log D.hi)) :=
      hg.comp Real.continuous_exp.continuousOn fun x hx =>
        ⟨(Real.log_le_iff_le_exp D.pos).mp hx.1, (Real.le_log_iff_exp_le hD_hi).mp hx.2⟩
    exact hcomp.mul (Real.continuous_exp.continuousOn.inv₀ fun x _ => (Real.exp_pos x).ne')
  have hint_log : IntegrableOn (fun u : ℝ => g u * u⁻¹) (D : Set ℝ) logHaar := by
    rw [IntegrableOn, logHaar, Profile.exp_measurableEmbedding.restrict_map,
      Profile.exp_measurableEmbedding.integrable_map_iff, hpre]
    exact hcont_exp.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  refine ⟨hint_log, ?_⟩
  rw [logHaar, Profile.exp_measurableEmbedding.setIntegral_map, hpre,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlog_le]
  have hchg := intervalIntegral.integral_comp_mul_deriv' (f := Real.exp) (f' := Real.exp)
    (g := fun u : ℝ => g u / u ^ 2) (a := Real.log D.lo) (b := Real.log D.hi)
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
    (by
      rw [Set.uIcc_of_le hlog_le]
      have himg : Real.exp '' Set.Icc (Real.log D.lo) (Real.log D.hi) ⊆ Set.Icc D.lo D.hi := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨(Real.log_le_iff_le_exp D.pos).mp hx.1, (Real.le_log_iff_exp_le hD_hi).mp hx.2⟩
      exact (hg.div (continuousOn_pow 2) fun u hu => pow_ne_zero 2 (lt_of_lt_of_le D.pos hu.1).ne').mono himg)
  rw [Real.exp_log D.pos, Real.exp_log hD_hi] at hchg
  rw [← hchg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  dsimp only [Function.comp_apply]
  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp [hexp_ne]

/-- Period-folded identity for `slotPairContactA`: for any prime `p`, period refinement
`(D_k, S_max, pieceAt)` of `part`, and natural-number step function `f` supported on `part`,
`∑ m, (D_k m).width * slotPairContactA p (fun s => s.val) (fun s => (pieceAt m s).elim 0 vNat) = C_p0 p.val f`. -/
theorem slotPairContactA_period_folded {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Nat.Primes) (part : SlotPartition ι)
    {u_min u_max : ℝ} (hu_min : 0 < u_min)
    (hbounds : ∀ i : ι, u_min ≤ (part.piece i).lo ∧ (part.piece i).hi ≤ u_max)
    (D₀ : Band) (hD₀ : Period p D₀) (hD₀_le : D₀.hi ≤ u_min)
    {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option ι)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ m : Fin K_p, (D_k m : Set ℝ)) = (D₀ : Set ℝ))
    (hgt_Smax : ∀ (m : Fin K_p) (s : ℕ), S_max < s →
      ∀ u ∈ (D_k m : Set ℝ), ∀ i : ι, (p.val : ℝ) ^ s * u ∉ (part.piece i : Set ℝ))
    (hpieceAt : ∀ (m : Fin K_p) (s : Fin (S_max + 1)),
      match pieceAt m s with
      | some i => ∀ u ∈ (D_k m : Set ℝ), (p.val : ℝ) ^ s.val * u ∈ (part.piece i : Set ℝ)
      | none => ∀ u ∈ (D_k m : Set ℝ), ∀ i : ι, (p.val : ℝ) ^ s.val * u ∉ (part.piece i : Set ℝ))
    (f : ℝ → ℝ) (vNat : ι → ℕ)
    (hf_on : ∀ i, ∀ u ∈ (part.piece i : Set ℝ), f u = (vNat i : ℝ))
    (hf_out : ∀ u, (∀ i, u ∉ (part.piece i : Set ℝ)) → f u = 0) :
    ∑ m : Fin K_p, (D_k m).width *
        slotPairContactA p (fun s : Fin (S_max + 1) => s.val)
          (fun s => (pieceAt m s).elim 0 vNat) =
      C_p0 p.val f := by
  let fC : ℝ → ℂ := fun u => (f u : ℂ)
  have hK_im : ∀ y : ℝ, (K_corr fC fC y).im = 0 := fun y => by
    unfold K_corr fC
    have hfun : (fun u : ℝ => (f (u / y) : ℂ) * star (f u : ℂ) / (u : ℂ) ^ 2) =
        fun u : ℝ => ((f (u / y) * f u / u ^ 2 : ℝ) : ℂ) := by
      ext u; simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; rfl
    rw [hfun, integral_complex_ofReal, Complex.ofReal_im]
  have hK_fold : ∀ d : ℕ, (K_corr fC fC ((p.val : ℝ) ^ d)).re =
      ∑ m : Fin K_p, (D_k m).width *
        ∑ s₂ : Fin (S_max + 1),
          if hd : d ≤ s₂.val then
            ((p.val : ℝ) ^ s₂.val)⁻¹ *
              ((pieceAt m ⟨s₂.val - d, by omega⟩).elim (0 : ℝ) (fun i => (vNat i : ℝ)) *
               (pieceAt m s₂).elim (0 : ℝ) (fun i => (vNat i : ℝ)))
          else 0 := fun d =>
    K_corr_period_folded p part hu_min hbounds D₀ hD₀ hD₀_le D_k pieceAt
      hD_disj hD_union hgt_Smax hpieceAt f f (fun i => (vNat i : ℝ)) (fun i => (vNat i : ℝ))
      hf_on hf_out hf_on hf_out d
  have hK_zero : ∀ j : ℕ, S_max ≤ j → K_corr fC fC ((p.val : ℝ) ^ (j + 1)) = 0 := by
    intro j hj
    apply Complex.ext
    · rw [Complex.zero_re, hK_fold (j + 1)]
      refine Finset.sum_eq_zero fun m _ => ?_
      have h0 : (∑ s₂ : Fin (S_max + 1),
          if hd : j + 1 ≤ s₂.val then
            ((p.val : ℝ) ^ s₂.val)⁻¹ *
              ((pieceAt m ⟨s₂.val - (j + 1), by omega⟩).elim (0 : ℝ) (fun i => (vNat i : ℝ)) *
               (pieceAt m s₂).elim (0 : ℝ) (fun i => (vNat i : ℝ)))
          else 0) = 0 :=
        Finset.sum_eq_zero fun s₂ _ => dite_eq_right (by omega)
      rw [h0, mul_zero]
    · rw [Complex.zero_im, hK_im]
  -- Evaluate `C_p0 p.val f = Real.log p.val * ∑ j ∈ range S_max, (K_corr fC fC (p^(j+1))).re`.
  have hCp0_eq : C_p0 p.val f =
      Real.log p.val * ∑ j ∈ Finset.range S_max, (K_corr fC fC ((p.val : ℝ) ^ (j + 1))).re := by
    unfold C_p0 C_p0_inner
    have htsum : (∑' j : ℕ, (1 / 2 : ℂ) *
          (K_corr fC fC ((p.val : ℝ) ^ (j + 1)) + star (K_corr fC fC ((p.val : ℝ) ^ (j + 1))))) =
        ((∑ j ∈ Finset.range S_max, (K_corr fC fC ((p.val : ℝ) ^ (j + 1))).re : ℝ) : ℂ) := by
      rw [tsum_eq_sum (s := Finset.range S_max)]
      · push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        apply Complex.ext
        · simp; ring
        · simp [hK_im]
      · intro j hj
        rw [Finset.mem_range, not_lt] at hj
        rw [hK_zero j hj, star_zero, add_zero, mul_zero]
    rw [htsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hCp0_eq]
  simp_rw [hK_fold]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  congr 1
  -- Match `slotPairContactA p s (ord m) = Real.log p.val * ∑ j ∈ range S_max, ∑ s₂, ...`
  unfold slotPairContactA
  rw [Finset.sum_comm (s := Finset.range S_max), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  have hcast : ∀ s : Fin (S_max + 1),
      ((Option.elim (pieceAt m s) (0 : ℕ) vNat : ℕ) : ℝ) =
        Option.elim (pieceAt m s) (0 : ℝ) (fun i => (vNat i : ℝ)) := by
    intro s; cases pieceAt m s <;> simp
  have hR_filt :
      (Real.log p.val * ∑ j ∈ Finset.range S_max,
        if hd : j + 1 ≤ s₂.val then
          ((p.val : ℝ) ^ s₂.val)⁻¹ *
            ((pieceAt m ⟨s₂.val - (j + 1), by omega⟩).elim (0 : ℝ) (fun i => (vNat i : ℝ)) *
             (pieceAt m s₂).elim (0 : ℝ) (fun i => (vNat i : ℝ)))
        else 0) =
      ∑ j ∈ (Finset.range S_max).filter (fun j => j + 1 ≤ s₂.val),
        Real.log p.val *
          if hd : j + 1 ≤ s₂.val then
            ((p.val : ℝ) ^ s₂.val)⁻¹ *
              ((pieceAt m ⟨s₂.val - (j + 1), by omega⟩).elim (0 : ℝ) (fun i => (vNat i : ℝ)) *
               (pieceAt m s₂).elim (0 : ℝ) (fun i => (vNat i : ℝ)))
          else 0 := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    have hlt : ¬ (j + 1 ≤ s₂.val) := fun h => hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    rw [dite_eq_right hlt, mul_zero]
  rw [hR_filt]
  refine Finset.sum_bij
    (fun s₁ _ => s₂.val - s₁.val - 1)
    (fun s₁ hs₁ => by
      have hlt : s₁.val < s₂.val := (Finset.mem_filter.mp hs₁).2
      have hs2 : s₂.val < S_max + 1 := s₂.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
    (fun s₁ hs₁ s₁' hs₁' hEq => by
      have h1 : s₁.val < s₂.val := (Finset.mem_filter.mp hs₁).2
      have h2 : s₁'.val < s₂.val := (Finset.mem_filter.mp hs₁').2
      exact Fin.ext (by omega))
    (fun j hj => by
      have hj_le : j + 1 ≤ s₂.val := (Finset.mem_filter.mp hj).2
      refine ⟨⟨s₂.val - (j + 1), by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        by dsimp only; omega⟩)
    (fun s₁ hs₁ => by
      have hlt : s₁.val < s₂.val := (Finset.mem_filter.mp hs₁).2
      have hd : s₂.val - s₁.val - 1 + 1 ≤ s₂.val := by omega
      rw [dite_eq_left hd]
      have hs1_eq : (⟨s₂.val - (s₂.val - s₁.val - 1 + 1), by omega⟩ : Fin (S_max + 1)) = s₁ :=
        Fin.ext (by dsimp only; omega)
      rw [hs1_eq, ← hcast s₁, ← hcast s₂]
      unfold contactR
      rw [max_eq_right (Int.ofNat_le.mpr hlt.le), zpow_neg, zpow_natCast]
      ring)

/-- Any finite family of elements in a number field `K` can be cleared into `𝓞 K` by a single
strictly positive rational integer `C : ℕ` (`0 < C`). -/
theorem exists_nat_clear_finite {K : Type} [Field K] [NumberField K]
    {α : Type*} [Fintype α] (f : α → K) :
    ∃ C : ℕ, 0 < C ∧ ∀ a : α, ∃ z : 𝓞 K, (z : K) = (C : K) * f a := by
  obtain ⟨⟨d, hd_mem⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) f
  have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
  have hd_K_ne : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd_ne
  -- Take `C = |(minpoly ℤ d).coeff 0| > 0`; since `minpoly ℤ d` evaluates to `0` at `d`, `d ∣ (C : 𝓞 K)`!
  let P : Polynomial ℤ := minpoly ℤ d
  have hint_d : IsIntegral ℤ d := IsIntegral.of_finite ℤ d
  have hP_irred : Irreducible P := minpoly.irreducible hint_d
  have hc0_ne : P.coeff 0 ≠ 0 := by
    intro hc0
    have hX_dvd : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨Q, hQ⟩ := hX_dvd
    have hdeg_pos : 0 < P.natDegree := minpoly.natDegree_pos hint_d
    have hQ_ne : Q ≠ 0 := fun h0 => hP_irred.ne_zero (by rw [hQ, h0, mul_zero])
    have haeval : Polynomial.aeval d P = 0 := minpoly.aeval ℤ d
    rw [hQ, map_mul, Polynomial.aeval_X] at haeval
    rcases mul_eq_zero.mp haeval with h0 | hQ0
    · exact hd_ne h0
    · have hX_nu : ¬ IsUnit (Polynomial.X : Polynomial ℤ) := by
        intro hu
        have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
        simp at h1
      have hQ_u : IsUnit Q := (hP_irred.isUnit_or_isUnit hQ).resolve_left hX_nu
      have hQ_deg : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hQ_u
      have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
      rw [hQ_eq, Polynomial.aeval_C] at hQ0
      have hQc0 : Q.coeff 0 = 0 := by
        have h1 : ((Q.coeff 0 : ℤ) : K) = 0 := congrArg (algebraMap (𝓞 K) K) hQ0
        exact Int.cast_eq_zero.mp h1
      exact hQ_ne (by rw [hQ_eq, hQc0, map_zero])
  let C : ℕ := (P.coeff 0).natAbs
  have hC_pos : 0 < C := Int.natAbs_pos.mpr hc0_ne
  -- Write `P.coeff 0 = d * q` in `𝓞 K` using `X * P.divX + C (P.coeff 0) = P`.
  have hP_split : Polynomial.X * P.divX + Polynomial.C (P.coeff 0) = P :=
    Polynomial.X_mul_divX_add P
  have haeval0 : d * Polynomial.aeval d P.divX + (P.coeff 0 : 𝓞 K) = 0 := by
    have h : Polynomial.aeval d P = 0 := minpoly.aeval ℤ d
    rw [← hP_split, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
    exact h
  have hd_dvd_c0 : ∃ q : 𝓞 K, (P.coeff 0 : 𝓞 K) = d * q :=
    ⟨-(Polynomial.aeval d P.divX), by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right haeval0⟩
  obtain ⟨q, hq⟩ := hd_dvd_c0
  have hd_dvd_C : ∃ qC : 𝓞 K, (C : 𝓞 K) = d * qC := by
    rcases Int.natAbs_eq (P.coeff 0) with hpos | hneg
    · refine ⟨q, ?_⟩
      have hcast : ((C : ℕ) : ℤ) = P.coeff 0 := hpos.symm
      rw [← Int.cast_natCast (R := 𝓞 K), hcast, hq]
    · refine ⟨-q, ?_⟩
      have hcast : ((C : ℕ) : ℤ) = -(P.coeff 0) := by linarith
      rw [← Int.cast_natCast (R := 𝓞 K), hcast, Int.cast_neg, hq, mul_neg]
  obtain ⟨qC, hqC⟩ := hd_dvd_C
  refine ⟨C, hC_pos, fun a => ?_⟩
  obtain ⟨za, hza⟩ := hd a
  refine ⟨qC * za, ?_⟩
  have h1 : (za : K) = (d : K) * f a := by simpa [Algebra.smul_def] using hza
  have h2 : (C : K) = (d : K) * (qC : K) := by
    have := congrArg (algebraMap (𝓞 K) K) hqC
    simpa [map_mul, map_natCast] using this
  rw [show ((qC * za : 𝓞 K) : K) = (qC : K) * (za : K) from map_mul (algebraMap (𝓞 K) K) qC za, h1, h2]
  ring

/-! ### 3.3 Symmetric-Block and Scalar-Block Local Volume Bridge (`localColength` → `pf.X.volume`) -/

/-- `valDomainOC p` on a positive natural number `C` equals `-Real.log ‖(C : ℂ_[p])‖`. -/
lemma valDomainOC_natCast {p : Nat.Primes} {C : ℕ} (hC : 0 < C) :
    (valDomainOC p).val (C : OC p) = -Real.log ‖(C : ℂ_[p])‖ := by
  have hne : (C : OC p) ≠ 0 := by
    intro h0
    have h1 : (C : ℂ_[p]) = 0 := by
      have := congrArg Subtype.val h0
      simpa using this
    exact hC.ne' (Nat.cast_eq_zero.mp h1)
  simp only [valDomainOC, ite_eq_right hne]
  rfl

/-- Period-folded `C`-scaled leading request for the symmetric block `none` at place `v`,
matching `frameBlocks` (`Fin.rev` / `ShortRows.symMatrix` indexing) and `SymLocalVolume.lem_E2base_localColength`. -/
def symLeadReq {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) {C : ℕ}
    (hclear : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    {K_p S_max : ℕ} (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    LocalReq v.resPrime (EM spec.base pf.M)
      ((Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ)) (2 * pf.m + 1) :=
  let F_invZ : Matrix (Fin 2) (Fin 2) ℤ := (flagMatZ pf v)⁻¹
  let S_invZ : Matrix (Fin (2 * pf.m + 1)) (Fin (2 * pf.m + 1)) (𝓞 (EM spec.base pf.M)) :=
    symFlagMatrixInt (2 * pf.m) (fun i j => (F_invZ i j : 𝓞 (EM spec.base pf.M)))
  let rowK : Fin (S_max + 1) × Fin (2 * pf.m + 1) → Fin (2 * pf.m + 1) → 𝓞 (EM spec.base pf.M) :=
    fun sk j => ∑ l : Fin (2 * pf.m + 1), (hclear sk.2 l).choose * S_invZ l j
  { slot := fun skg => (skg.1.1.val, Jets.emb v skg.2⁻¹)
    row := fun skg j => (fontaineModel v.resPrime).const (EM spec.base pf.M) (skg.2⁻¹ • rowK skg.1 j)
    order := fun skg => (pieceAt m skg.1.1).elim 0 fun i =>
      pf.m * (2 * fsp.tNat i - fsp.aNat i) + (2 * pf.m - skg.1.2.val) * fsp.aNat i }

/-- Helper: the integral row `rowK` of `symLeadReq` coerces to
`C * symMatrix (2 * pf.m) (markMatEM * (flagMatZ)⁻¹)`. -/
private lemma symLeadReq_rowK_coe {pf : PresentedFrame spec}
    (v : FinPlace (EM spec.base pf.M)) {C : ℕ}
    (hclear : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (k₁ j₁ : Fin (2 * pf.m + 1)) :
    let F_invZ : Matrix (Fin 2) (Fin 2) ℤ := (flagMatZ pf v)⁻¹
    let S_invZ : Matrix (Fin (2 * pf.m + 1)) (Fin (2 * pf.m + 1)) (𝓞 (EM spec.base pf.M)) :=
      symFlagMatrixInt (2 * pf.m) (fun i j => (F_invZ i j : 𝓞 (EM spec.base pf.M)))
    ((∑ l : Fin (2 * pf.m + 1), (hclear k₁ l).choose * S_invZ l j₁ : 𝓞 (EM spec.base pf.M)) : EM spec.base pf.M) =
      (C : EM spec.base pf.M) * symMatrix (2 * pf.m)
        (markMatEM spec pf.M * ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)))⁻¹) k₁ j₁ := by
  intro F_invZ S_invZ
  have hFinv_eq : F_invZ.map (Int.castRingHom (EM spec.base pf.M)) =
      ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)))⁻¹ := by
    have hdetZ : IsUnit (flagMatZ pf v).det := by rw [flagMatZ_det]; exact isUnit_one
    have hmulZ : flagMatZ pf v * F_invZ = 1 := Matrix.mul_nonsing_inv _ hdetZ
    have hmulE : (flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)) *
        F_invZ.map (Int.castRingHom (EM spec.base pf.M)) = 1 := by
      have h1 := congrArg (RingHom.mapMatrix (Int.castRingHom (EM spec.base pf.M))) hmulZ
      simpa [map_mul, map_one] using h1
    exact (Matrix.inv_eq_right_inv hmulE).symm
  change (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))
      (∑ l : Fin (2 * pf.m + 1), (hclear k₁ l).choose * S_invZ l j₁) = _
  rw [map_sum (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)), symMatrix_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))]
  change ((hclear k₁ l).choose : EM spec.base pf.M) * (S_invZ l j₁ : EM spec.base pf.M) = _
  rw [(hclear k₁ l).choose_spec, mul_assoc]
  congr 1
  rw [symFlagMatrixInt_coe_eq_symMatrix, ← hFinv_eq]
  congr 1

/-- Helper: per-slot `ℂ_[p]`-linear independence of the rows `rowK` of `symLeadReq`. -/
private lemma symLeadReq_hIndK {pf : PresentedFrame spec}
    (v : FinPlace (EM spec.base pf.M)) {C : ℕ} (hC : 0 < C)
    (hclear : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (S_max : ℕ) (s₀ : ℕ) :
    let σ_E : Fontaine.Branch v.resPrime (EM spec.base pf.M) :=
      (algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding
    let F_invZ : Matrix (Fin 2) (Fin 2) ℤ := (flagMatZ pf v)⁻¹
    let S_invZ : Matrix (Fin (2 * pf.m + 1)) (Fin (2 * pf.m + 1)) (𝓞 (EM spec.base pf.M)) :=
      symFlagMatrixInt (2 * pf.m) (fun i j => (F_invZ i j : 𝓞 (EM spec.base pf.M)))
    let rowK : Fin (S_max + 1) × Fin (2 * pf.m + 1) → Fin (2 * pf.m + 1) → 𝓞 (EM spec.base pf.M) :=
      fun sk j => ∑ l : Fin (2 * pf.m + 1), (hclear sk.2 l).choose * S_invZ l j
    LinearIndependent ℂ_[v.resPrime]
      (fun (sk : {sk : Fin (S_max + 1) × Fin (2 * pf.m + 1) // sk.1.val = s₀})
           (j : Fin (2 * pf.m + 1)) => σ_E (rowK sk.1 j : EM spec.base pf.M)) := by
  intro σ_E F_invZ S_invZ rowK
  let M_v : Matrix (Fin 2) (Fin 2) (EM spec.base pf.M) :=
    markMatEM spec pf.M * ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)))⁻¹
  have hli_base := (symPowPivotSysRev (fontaineModel v.resPrime) σ_E pf.m
    (fun s : Fin (S_max + 1) => s.val) Fin.val_injective (flagMatZ pf v) (flagMatZ_det pf v)
    (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M)
    (fun _ => 0) (fun _ => 0)).slot_indep (s₀ : ℤ)
  have hC_ne : (C : ℂ_[v.resPrime]) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let eSub : {sk : Fin (S_max + 1) × Fin (2 * pf.m + 1) // sk.1.val = s₀} ≃
      {sk : Fin (S_max + 1) × Fin (2 * pf.m + 1) // (sk.1.val : ℤ) = (s₀ : ℤ)} :=
    Equiv.subtypeEquivRight fun _ => Int.ofNat_inj.symm
  have hli_e := hli_base.comp eSub eSub.injective
  rw [Fintype.linearIndependent_iff] at hli_e
  apply hli_e c
  ext j
  have hj := congrFun hc j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
  have hrew : (∑ sk : {sk : Fin (S_max + 1) × Fin (2 * pf.m + 1) // sk.1.val = s₀},
      c sk * σ_E (rowK sk.1 j : EM spec.base pf.M)) =
      (C : ℂ_[v.resPrime]) * ∑ sk : {sk : Fin (S_max + 1) × Fin (2 * pf.m + 1) // sk.1.val = s₀},
        c sk * ((fun (i : {sk : Fin (S_max + 1) × Fin (2 * pf.m + 1) // (sk.1.val : ℤ) = (s₀ : ℤ)})
            (j : Fin (2 * pf.m + 1)) =>
            evH (fontaineModel v.resPrime)
              ((symPowPivotSysRev (fontaineModel v.resPrime) σ_E pf.m
                (fun s : Fin (S_max + 1) => s.val) Fin.val_injective (flagMatZ pf v) (flagMatZ_det pf v)
                (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M)
                (fun _ => 0) (fun _ => 0)).rows i.1).slot
              ((symPowPivotSysRev (fontaineModel v.resPrime) σ_E pf.m
                (fun s : Fin (S_max + 1) => s.val) Fin.val_injective (flagMatZ pf v) (flagMatZ_det pf v)
                (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M)
                (fun _ => 0) (fun _ => 0)).rows i.1).thick_pos
              (((symPowPivotSysRev (fontaineModel v.resPrime) σ_E pf.m
                (fun s : Fin (S_max + 1) => s.val) Fin.val_injective (flagMatZ pf v) (flagMatZ_det pf v)
                (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M)
                (fun _ => 0) (fun _ => 0)).rows i.1).row j)) ∘ eSub) sk j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun sk _ => ?_
    have hcoe := symLeadReq_rowK_coe v hclear sk.1.2 j
    have hev : evH (fontaineModel v.resPrime)
        ((symPowPivotSysRev (fontaineModel v.resPrime) σ_E pf.m
          (fun s : Fin (S_max + 1) => s.val) Fin.val_injective (flagMatZ pf v) (flagMatZ_det pf v)
          (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M)
          (fun _ => 0) (fun _ => 0)).rows (eSub sk).1).slot
        ((symPowPivotSysRev (fontaineModel v.resPrime) σ_E pf.m
          (fun s : Fin (S_max + 1) => s.val) Fin.val_injective (flagMatZ pf v) (flagMatZ_det pf v)
          (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M)
          (fun _ => 0) (fun _ => 0)).rows (eSub sk).1).thick_pos
        (((symPowPivotSysRev (fontaineModel v.resPrime) σ_E pf.m
          (fun s : Fin (S_max + 1) => s.val) Fin.val_injective (flagMatZ pf v) (flagMatZ_det pf v)
          (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M)
          (fun _ => 0) (fun _ => 0)).rows (eSub sk).1).row j) =
        σ_E (symMatrix (2 * pf.m) M_v sk.1.2 j) :=
      algebraicLiftH_ev (fontaineModel v.resPrime) (sk.1.1.val : ℤ) _ σ_E (symMatrix (2 * pf.m) M_v sk.1.2 j)
    simp only [Function.comp_apply, hev]
    rw [show (rowK sk.1 j : EM spec.base pf.M) = (C : EM spec.base pf.M) * symMatrix (2 * pf.m) M_v sk.1.2 j from hcoe,
      map_mul, map_natCast]
    ring
  rw [hrew] at hj
  exact (mul_eq_zero.mp hj).resolve_left hC_ne

/-- Polymorphic kernel-fast helper for `symLeadReq_indep`: proves `req.Indep` for any
Galois-equivariant `LocalReq` with slots `(s i, Jets.emb v g⁻¹)` over an abstract Galois number field `K`. -/
private lemma galoisEquivReq_indep_of_fields
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (v : FinPlace K) (s q : ι → ℕ) (rowK : ι → Fin d → 𝓞 K)
    (req : LocalReq v.resPrime K (ι × Gal(K / ℚ)) d)
    (hslot : ∀ ig, req.slot ig = (s ig.1, Jets.emb v ig.2⁻¹))
    (hrow : ∀ ig j, req.row ig j = (fontaineModel v.resPrime).const K (ig.2⁻¹ • rowK ig.1 j))
    (horder : ∀ ig, req.order ig = q ig.1)
    (hIndK : ∀ s₀ : ℕ, LinearIndependent ℂ_[v.resPrime]
      (fun (i : {i : ι // s i = s₀}) (j : Fin d) =>
        ((algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding) (rowK i.1 j : K))) :
    req.Indep := by
  let emb_v : Fontaine.Branch v.resPrime K :=
    (algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding
  have hreq_eq : req = galoisEquivReq (p := v.resPrime) (K := K) emb_v s q rowK := by
    cases req with | mk sl ro or =>
    dsimp only at hslot hrow horder
    congr 1
    · funext ⟨i, g⟩
      rw [hslot (i, g)]
      refine Prod.ext rfl ?_
      ext x
      change (algebraMap _ _) (v.embedding ((g⁻¹)⁻¹ x)) = (algebraMap _ _) (v.embedding (g x))
      rw [inv_inv]
    · funext ig j; exact hrow ig j
    · funext ig; exact horder ig
  rw [hreq_eq]
  exact galoisEquivReq_indep emb_v s q rowK hIndK

/-- `symLeadReq` is ALWAYS independent (`LocalReq.Indep`) for every `C > 0`. -/
theorem symLeadReq_indep {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) {C : ℕ} (hC : 0 < C)
    (hclear : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    {K_p S_max : ℕ} (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    (symLeadReq fsp v hclear pieceAt m).Indep := by
  let F_invZ : Matrix (Fin 2) (Fin 2) ℤ := (flagMatZ pf v)⁻¹
  let S_invZ : Matrix (Fin (2 * pf.m + 1)) (Fin (2 * pf.m + 1)) (𝓞 (EM spec.base pf.M)) :=
    symFlagMatrixInt (2 * pf.m) (fun i j => (F_invZ i j : 𝓞 (EM spec.base pf.M)))
  let rowK : Fin (S_max + 1) × Fin (2 * pf.m + 1) → Fin (2 * pf.m + 1) → 𝓞 (EM spec.base pf.M) :=
    fun sk j => ∑ l : Fin (2 * pf.m + 1), (hclear sk.2 l).choose * S_invZ l j
  let s_fn : Fin (S_max + 1) × Fin (2 * pf.m + 1) → ℕ := fun sk => sk.1.val
  let q_fn : Fin (S_max + 1) × Fin (2 * pf.m + 1) → ℕ := fun sk =>
    (pieceAt m sk.1).elim 0 fun i =>
      pf.m * (2 * fsp.tNat i - fsp.aNat i) + (2 * pf.m - sk.2.val) * fsp.aNat i
  exact galoisEquivReq_indep_of_fields v s_fn q_fn rowK
    (symLeadReq fsp v hclear pieceAt m) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (symLeadReq_hIndK v hC hclear S_max)

/-- Polymorphic kernel-fast helper for `localColength_symLeadReq_formula`, factored over an abstract
Galois number field `K` to avoid unfolding `EM spec.base pf.M` inside the kernel. -/
private lemma localColength_galoisEquivReq_sym
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (v : FinPlace K) (m_half S_max : ℕ)
    (flagZ : Matrix (Fin 2) (Fin 2) ℤ) (hflagZ : flagZ.det = 1)
    (markK : Matrix (Fin 2) (Fin 2) K) (hmarkK : markK.det = 1)
    {C : ℕ} (hC : 0 < C)
    (rowK : Fin (S_max + 1) × Fin (2 * m_half + 1) → Fin (2 * m_half + 1) → 𝓞 K)
    (hrowK : ∀ sk j, (rowK sk j : K) =
      (C : K) * symMatrix (2 * m_half) (markK * (flagZ.map (Int.castRingHom K))⁻¹) sk.2 j)
    (a_m t_m : Fin (S_max + 1) → ℕ) (hat : ∀ s, a_m s ≤ 2 * t_m s)
    (req : LocalReq v.resPrime K ((Fin (S_max + 1) × Fin (2 * m_half + 1)) × Gal(K / ℚ)) (2 * m_half + 1))
    (hslot : ∀ skg, req.slot skg = (skg.1.1.val, Jets.emb v skg.2⁻¹))
    (hrow : ∀ skg j, req.row skg j = (fontaineModel v.resPrime).const K (skg.2⁻¹ • rowK skg.1 j))
    (horder : ∀ skg, req.order skg =
      m_half * (2 * t_m skg.1.1 - a_m skg.1.1) + (2 * m_half - skg.1.2.val) * a_m skg.1.1)
    (hIndK : ∀ s₀ : ℕ, LinearIndependent ℂ_[v.resPrime]
      (fun (sk : {sk : Fin (S_max + 1) × Fin (2 * m_half + 1) // sk.1.val = s₀})
           (j : Fin (2 * m_half + 1)) =>
        ((algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding) (rowK sk.1 j : K)))
    (hInd : req.Indep)
    (w_u : ℝ) :
    localColength req hInd (fun k_idx => ((m_half : ℝ) - (k_idx.val : ℝ)) * w_u) -
      (valDomainOC v.resPrime).val (C : OC v.resPrime) *
        ∑ x : (Fin (S_max + 1) × Fin (2 * m_half + 1)) × Gal(K / ℚ),
          (req.order x : ℝ) * ((v.resPrime.val : ℝ) ^ (req.slot x).1)⁻¹ =
      (Module.finrank ℚ K : ℝ) *
        ((dynkinIndex (2 * m_half) : ℝ) *
          (realWeightedPivotSum (fontaineModel v.resPrime)
            (rank2MarkSys (fontaineModel v.resPrime)
              ((algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding)
              (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
              flagZ hflagZ (fun _ => markK) (fun _ => hmarkK) a_m)
            ![w_u / 2, -(w_u / 2)] -
            (1 / 2 : ℝ) * slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) a_m) +
          (symRank (2 * m_half) : ℝ) *
            slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (fun s => 2 * m_half * t_m s)) +
      ((Module.finrank ℚ K : ℝ) * differentVal v.resPrime K / 2) *
        ∑ sk : Fin (S_max + 1) × Fin (2 * m_half + 1),
          ((m_half * (2 * t_m sk.1 - a_m sk.1) + (2 * m_half - sk.2.val) * a_m sk.1 : ℕ) : ℝ) ^ 2 *
            ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹ := by
  let F := fontaineModel v.resPrime
  let σ_E : K →+* ℂ_[v.resPrime] := (algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding
  let s_fn : Fin (S_max + 1) × Fin (2 * m_half + 1) → ℕ := fun sk => sk.1.val
  let q_fn : Fin (S_max + 1) × Fin (2 * m_half + 1) → ℕ := fun sk =>
    m_half * (2 * t_m sk.1 - a_m sk.1) + (2 * m_half - sk.2.val) * a_m sk.1
  let M_v : Matrix (Fin 2) (Fin 2) K := markK * (flagZ.map (Int.castRingHom K))⁻¹
  have hbase := lem_E2base_localColength v s_fn q_fn rowK hIndK req
    hslot hrow horder hInd (fun k_idx => ((m_half : ℝ) - (k_idx.val : ℝ)) * w_u)
  let sysBase := galoisEquivBaseSys (p := v.resPrime) (K := K) σ_E s_fn q_fn rowK hIndK
  let sysRev := symPowPivotSysRev F σ_E m_half (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
    flagZ hflagZ (fun _ => markK) (fun _ => hmarkK) a_m t_m
  let sysRevC : PivotSystem F (2 * m_half + 1) :=
    { ι := Fin (S_max + 1) × Fin (2 * m_half + 1)
      rows := fun sk =>
        { slot := (sk.1.val : ℤ)
          thick := max 1 (m_half * (2 * t_m sk.1 - a_m sk.1) + (2 * m_half) * a_m sk.1)
          thick_pos := le_max_left 1 _
          order := q_fn sk
          order_le := (Nat.add_le_add_left (Nat.mul_le_mul_right (a_m sk.1) (Nat.sub_le _ _)) _).trans
            (le_max_right 1 _)
          row := fun j => algebraicLiftH F (sk.1.val : ℤ) (le_max_left 1 _) σ_E (rowK sk j : K) }
      slot_indep := fun s₀ => by
        cases s₀ with
        | ofNat m₀ =>
          let e : {sk : Fin (S_max + 1) × Fin (2 * m_half + 1) // (sk.1.val : ℤ) = (m₀ : ℤ)} ≃
              {sk : Fin (S_max + 1) × Fin (2 * m_half + 1) // s_fn sk = m₀} :=
            Equiv.subtypeEquivRight fun _ => Int.ofNat_inj
          convert (hIndK m₀).comp e e.injective using 1
          ext sk j
          exact algebraicLiftH_ev F (sk.1.1.val : ℤ) (le_max_left 1 _) σ_E (rowK sk.1 j : K)
        | negSucc m₀ =>
          have : IsEmpty {sk : Fin (S_max + 1) × Fin (2 * m_half + 1) // (sk.1.val : ℤ) = Int.negSucc m₀} :=
            ⟨fun ⟨_, h⟩ => by omega⟩
          exact linearIndependent_empty_type }
  have hthick_le : ∀ sk : Fin (S_max + 1) × Fin (2 * m_half + 1),
      (sysBase.rows sk).thick ≤ (sysRevC.rows sk).thick := fun sk =>
    max_le_max_left 1 (Nat.add_le_add_left (Nat.mul_le_mul_right (a_m sk.1) (Nat.sub_le _ _)) _)
  have hred := realWeightedPivotSum_of_redH F sysBase sysRevC (Equiv.refl _) (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl) hthick_le
    (fun sk j => algebraicLiftH_redH F (sk.1.val : ℤ) (le_max_left 1 _) (hthick_le sk) σ_E (rowK sk j : K))
    (fun k_idx => ((m_half : ℝ) - (k_idx.val : ℝ)) * w_u)
  have hC_K_ne : (C : K) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  let uC : ∀ sk : Fin (S_max + 1) × Fin (2 * m_half + 1),
      (H F (sysRev.rows sk).slot (sysRev.rows sk).thick)ˣ := fun sk =>
    { val := algebraicLiftH F (sk.1.val : ℤ) (le_max_left 1 _) σ_E (C : K)
      inv := algebraicLiftH F (sk.1.val : ℤ) (le_max_left 1 _) σ_E ((C : K)⁻¹)
      val_inv := by rw [← map_mul, mul_inv_cancel₀ hC_K_ne, map_one]
      inv_val := by rw [← map_mul, inv_mul_cancel₀ hC_K_ne, map_one] }
  have hscale := realWeightedPivotSum_row_scale F sysRev sysRevC (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) uC
    (fun sk j => by
      change algebraicLiftH F (sk.1.val : ℤ) (le_max_left 1 _) σ_E (rowK sk j : K) =
        algebraicLiftH F (sk.1.val : ℤ) (le_max_left 1 _) σ_E (C : K) *
          algebraicLiftH F (sk.1.val : ℤ) (le_max_left 1 _) σ_E (symMatrix (2 * m_half) M_v sk.2 j)
      rw [hrowK sk j, map_mul]
      rfl)
    (fun k_idx => ((m_half : ℝ) - (k_idx.val : ℝ)) * w_u)
  have hsym := lem_E2sym_pivotSum_rev F σ_E m_half (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
    flagZ hflagZ (fun _ => markK) (fun _ => hmarkK) a_m t_m hat w_u
  have hC_shift :
      (Module.finrank ℚ K : ℝ) *
        (∑ sk : Fin (S_max + 1) × Fin (2 * m_half + 1),
          ((sysRev.rows sk).order : ℝ) * (v.resPrime.val : ℝ) ^ (-(sysRev.rows sk).slot) *
            νR (evH F (sysRev.rows sk).slot (sysRev.rows sk).thick_pos (uC sk : H _ _ _))) =
      (valDomainOC v.resPrime).val (C : OC v.resPrime) *
        ∑ x : (Fin (S_max + 1) × Fin (2 * m_half + 1)) × Gal(K / ℚ),
          (req.order x : ℝ) * ((v.resPrime.val : ℝ) ^ (req.slot x).1)⁻¹ := by
    conv_rhs => rw [Fintype.sum_prod_type]
    have hgal_card : Fintype.card Gal(K / ℚ) = Module.finrank ℚ K := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have hinner : ∀ sk : Fin (S_max + 1) × Fin (2 * m_half + 1),
        (∑ g : Gal(K / ℚ), (req.order (sk, g) : ℝ) * ((v.resPrime.val : ℝ) ^ (req.slot (sk, g)).1)⁻¹) =
          (Module.finrank ℚ K : ℝ) * ((q_fn sk : ℝ) * ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹) := fun sk => by
      have hterm : ∀ g : Gal(K / ℚ),
          (req.order (sk, g) : ℝ) * ((v.resPrime.val : ℝ) ^ (req.slot (sk, g)).1)⁻¹ =
            (q_fn sk : ℝ) * ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹ := fun g => by
        rw [horder (sk, g), hslot (sk, g)]
      rw [Finset.sum_congr rfl fun g _ => hterm g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hgal_card]
    have hsum_r :
        (∑ sk : Fin (S_max + 1) × Fin (2 * m_half + 1),
          ∑ g : Gal(K / ℚ), (req.order (sk, g) : ℝ) * ((v.resPrime.val : ℝ) ^ (req.slot (sk, g)).1)⁻¹) =
        (Module.finrank ℚ K : ℝ) *
          ∑ sk : Fin (S_max + 1) × Fin (2 * m_half + 1), (q_fn sk : ℝ) * ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun sk _ => hinner sk
    rw [hsum_r, valDomainOC_natCast hC, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun sk _ => ?_
    have hev : evH F (sysRev.rows sk).slot (sysRev.rows sk).thick_pos (uC sk : H _ _ _) = (C : ℂ_[v.resPrime]) := by
      change evH F (sk.1.val : ℤ) (le_max_left 1 _)
        (algebraicLiftH F (sk.1.val : ℤ) (le_max_left 1 _) σ_E (C : K)) = (C : ℂ_[v.resPrime])
      rw [algebraicLiftH_ev, map_natCast]
    rw [hev, show (sysRev.rows sk).order = q_fn sk from rfl,
      show (sysRev.rows sk).slot = (sk.1.val : ℤ) from rfl, zpow_neg, zpow_natCast]
    unfold νR
    ring
  rw [hbase, show realWeightedPivotSum F sysBase (fun k_idx => ((m_half : ℝ) - (k_idx.val : ℝ)) * w_u) =
      realWeightedPivotSum F sysRevC (fun k_idx => ((m_half : ℝ) - (k_idx.val : ℝ)) * w_u) from hred.symm,
    hscale, mul_add, hsym, hC_shift]
  ring

/-- Pointwise bridge: for ANY `v : FinPlace (EM spec.base pf.M)`, period piece `m`, and real weight `w_u`,
`localColength (symLeadReq ...) (fun k => ((pf.m : ℝ) - k.val) * w_u)` minus the `C`-scaling shift
equals `e * ((dynkinIndex (2*m)) * (rank2MarkSys pivotSum - (1/2) * slotPairContactA a) + symRank (2*m) * slotPairContactA (2*m*t)) + (e * differentVal / 2) * ∑ q^2 p^{-s}`! -/
private lemma localColength_symLeadReq_formula {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M)) {C : ℕ} (hC : 0 < C)
    (hclear : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    {K_p S_max : ℕ} (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (w_u : ℝ) :
    localColength (symLeadReq fsp v hclear pieceAt m)
        (symLeadReq_indep fsp v hC hclear pieceAt m)
        (fun k_idx => ((pf.m : ℝ) - (k_idx.val : ℝ)) * w_u) -
      (valDomainOC v.resPrime).val (C : OC v.resPrime) *
        ∑ x : (Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
          ((symLeadReq fsp v hclear pieceAt m).order x : ℝ) *
            ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear pieceAt m).slot x).1)⁻¹ =
      (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
        ((dynkinIndex (2 * pf.m) : ℝ) *
          (realWeightedPivotSum (fontaineModel v.resPrime)
            (rank2MarkSys (fontaineModel v.resPrime)
              ((algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding)
              (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
              (flagMatZ pf v) (flagMatZ_det pf v)
              (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M)
              (fun s => (pieceAt m s).elim 0 fsp.aNat))
            ![w_u / 2, -(w_u / 2)] -
            (1 / 2 : ℝ) * slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val)
              (fun s => (pieceAt m s).elim 0 fsp.aNat)) +
          (symRank (2 * pf.m) : ℝ) *
            slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val)
              (fun s => 2 * pf.m * (pieceAt m s).elim 0 fsp.tNat)) +
      ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * differentVal v.resPrime (EM spec.base pf.M) / 2) *
        ∑ sk : Fin (S_max + 1) × Fin (2 * pf.m + 1),
          ((pf.m * (2 * (pieceAt m sk.1).elim 0 fsp.tNat - (pieceAt m sk.1).elim 0 fsp.aNat) +
            (2 * pf.m - sk.2.val) * (pieceAt m sk.1).elim 0 fsp.aNat : ℕ) : ℝ) ^ 2 *
            ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹ := by
  let F_invZ : Matrix (Fin 2) (Fin 2) ℤ := (flagMatZ pf v)⁻¹
  let S_invZ : Matrix (Fin (2 * pf.m + 1)) (Fin (2 * pf.m + 1)) (𝓞 (EM spec.base pf.M)) :=
    symFlagMatrixInt (2 * pf.m) (fun i j => (F_invZ i j : 𝓞 (EM spec.base pf.M)))
  let rowK : Fin (S_max + 1) × Fin (2 * pf.m + 1) → Fin (2 * pf.m + 1) → 𝓞 (EM spec.base pf.M) :=
    fun sk j => ∑ l : Fin (2 * pf.m + 1), (hclear sk.2 l).choose * S_invZ l j
  refine localColength_galoisEquivReq_sym v pf.m S_max
    (flagMatZ pf v) (flagMatZ_det pf v) (markMatEM spec pf.M) (markMatEM_det spec pf.M) hC
    rowK (fun sk j => symLeadReq_rowK_coe v hclear sk.2 j)
    (fun s => (pieceAt m s).elim 0 fsp.aNat) (fun s => (pieceAt m s).elim 0 fsp.tNat)
    (fun s => by cases pieceAt m s with | none => simp | some i => exact fsp.haNat_le_2t i)
    (symLeadReq fsp v hclear pieceAt m)
    (fun _ => rfl) (fun _ _ => rfl)
    (fun ⟨sk, _⟩ => by dsimp only [symLeadReq]; cases pieceAt m sk.1 <;> simp)
    (symLeadReq_hIndK v hC hclear S_max)
    (symLeadReq_indep fsp v hC hclear pieceAt m) w_u

/-- Helper: for any `FrameSlotPartition pf`, the width-weighted sum of squared symmetric-block
orders equals `(∑ k_idx, R2_slot pf.F_data (symTargetProfile ... k_idx)) / card G`. -/
lemma qSqInt_of_R2_slot_eq {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) :
    (Fintype.card pf.F_data.G : ℝ) *
      (∑ i : Fin fsp.N_part, (fsp.part.piece i).width *
        ∑ k_idx : Fin (2 * pf.m + 1), (fsp.qSymNat i k_idx : ℝ) ^ 2) =
    ∑ k_idx : Fin (2 * pf.m + 1),
      R2_slot pf.F_data (symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx) := by
  have hterm : ∀ k_idx : Fin (2 * pf.m + 1),
      R2_slot pf.F_data (symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx) =
        (Fintype.card pf.F_data.G : ℝ) *
          ∑ i : Fin fsp.N_part, (fsp.part.piece i).width * (fsp.qSymNat i k_idx : ℝ) ^ 2 := fun k_idx => by
    rw [R2_slot_eq_sum_width fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
      _ (fun i _ => (fsp.qSymNat i k_idx : ℝ)) fsp.hdisj
      (fun i g u hu => fsp.hqSym_on i g k_idx u hu) (fun g u hu => fsp.hqSym_out g k_idx u hu)]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hgal : Fintype.card Gal(EM spec.base pf.M / ℚ) = Fintype.card pf.F_data.G :=
      Fintype.card_congr (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram).toEquiv
    rw [hgal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

private lemma isolatedMarkSystem_congr_order {p : Nat.Primes} (F : Fontaine p)
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) {a₁ a₂ : ℕ} (h1 : a₁ ≤ 2) (h2 : a₂ ≤ 2) (t : K) (h : a₁ = a₂) :
    isolatedMarkSystem F σ s a₁ h1 t = isolatedMarkSystem F σ s a₂ h2 t := by
  subst h; rfl

/-- An `isolatedMarkSystem` with order `0` has `realWeightedPivotSum = 0` at every shift `![y, -y]`. -/
lemma isolatedMarkSystem_order_zero {p : Nat.Primes} (F : Fontaine p)
    {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (σ : K →+* ℂ_[p]) (s : ℤ) (t : K) (y : ℝ) :
    realWeightedPivotSum F (isolatedMarkSystem F σ s 0 (by omega) t) ![y, -y] = 0 := by
  have hcont_l : Continuous (fun y : ℝ =>
      realWeightedPivotSum F (isolatedMarkSystem F σ s 0 (by omega) t) ![y, -y]) := by
    refine (realWeightedPivotSum_continuous F (isolatedMarkSystem F σ s 0 (by omega) t)).comp ?_
    refine continuous_pi fun j => ?_; fin_cases j
    · exact continuous_id
    · exact continuous_neg
  exact congrFun (Continuous.ext_on (valGroup_dense p) hcont_l continuous_const fun y hy => by
    let d : Fin 2 → ℝ := ![y, -y]
    have hd : ∀ j, d j ∈ ValGroup p := fun j => by fin_cases j <;> [exact hy; exact valGroup_neg hy]
    rw [realWeightedPivotSum_valGroup F (isolatedMarkSystem F σ s 0 (by omega) t) hd,
      isolatedMarkSystem_canonOrder, List.replicate_zero, weightedPivotSumFrom_isolatedMarkSystem_nil]) y

/-- Splitting an interval integral across a finite pairwise-disjoint cover by `Band`s. -/
lemma intervalIntegral_eq_sum_bands {α : Type*} (S : Finset α) (B : α → Band)
    {a b : ℝ} (hab : a ≤ b)
    (hdisj : (S : Set α).PairwiseDisjoint (fun x => (B x : Set ℝ)))
    (hunion : (⋃ x ∈ S, (B x : Set ℝ)) = Set.Ico a b)
    {g : ℝ → ℝ} (hg : MeasureTheory.IntegrableOn g (Set.Ico a b) MeasureTheory.volume) :
    ∫ z in a..b, g z = ∑ x ∈ S, ∫ z in (B x).lo..(B x).hi, g z := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Ico_eq_integral_Ioc, ← hunion]
  rw [MeasureTheory.integral_biUnion_finset S (fun x _ => (B x).measurableSet) hdisj
    (fun x hx => hg.mono_set (hunion ▸ Set.subset_biUnion_of_mem (u := fun y => (B y : Set ℝ)) hx))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [intervalIntegral.integral_of_le (B x).lt.le, ← MeasureTheory.integral_Ico_eq_integral_Ioc, Band.coe_eq]

/-- Every `z ≥ D₀.lo` falls into a unique nonnegative `p^s`-multiple of a `Period p D₀` band. -/
lemma exists_period_shift_mem {p : Nat.Primes} {D₀ : Band} (hD₀ : Period p D₀)
    {z : ℝ} (hz : D₀.lo ≤ z) :
    ∃ s : ℕ, z / (p.val : ℝ) ^ s ∈ (D₀ : Set ℝ) := by
  have hp1 : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := by linarith
  have hD₀_hi_pos : 0 < D₀.hi := D₀.pos.trans D₀.lt
  have hex : ∃ s : ℕ, z < (p.val : ℝ) ^ s * D₀.hi := by
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hp1).eventually (Filter.eventually_gt_atTop (z / D₀.hi)))
    exact ⟨s, (div_lt_iff₀ hD₀_hi_pos).mp (hs s le_rfl)⟩
  classical
  let s := Nat.find hex
  have hs_lt : z < (p.val : ℝ) ^ s * D₀.hi := Nat.find_spec hex
  have hs_ge : (p.val : ℝ) ^ s * D₀.lo ≤ z := by
    cases hs_eq : s with
    | zero => simpa using hz
    | succ s' =>
      have hmin : ¬ (z < (p.val : ℝ) ^ s' * D₀.hi) :=
        Nat.find_min hex (by omega : s' < s)
      have hge' : (p.val : ℝ) ^ s' * D₀.hi ≤ z := not_lt.mp hmin
      have hper : D₀.hi = (p.val : ℝ) * D₀.lo := hD₀
      rw [pow_succ, mul_assoc, ← hper]
      exact hge'
  refine ⟨s, ?_, ?_⟩
  · exact (le_div_iff₀ (pow_pos hp_pos s)).mpr (by linarith)
  · exact (div_lt_iff₀ (pow_pos hp_pos s)).mpr (by linarith)

/-- Decomposition of the scaled period bands `B(m, s) = (D_k m).scale (p^s)` matching the
two-band profile `spec.bands.aProfile = 1_{[a₁, b₁)} + 1_{[a₂, b₂)}` on the three intervals
`I₁ = [a₁, a₂)`, `I₂ = [a₂, b₂)`, `I₃ = [b₂, b₁)` (including degenerate cases `a₁ = a₂`,
`a₂ = b₂`, `b₂ = b₁`). -/
lemma sym_scaledBands_partition_aProfile {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (p : Nat.Primes)
    (D₀ : Band) (hD₀ : Period p D₀) (hD₀_le : D₀.hi ≤ fsp.u_min)
    {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ m : Fin K_p, (D_k m : Set ℝ)) = (D₀ : Set ℝ))
    (hgt_Smax : ∀ (m : Fin K_p) (s : ℕ), S_max < s →
      ∀ u ∈ (D_k m : Set ℝ), ∀ i : Fin fsp.N_part, (p.val : ℝ) ^ s * u ∉ (fsp.part.piece i : Set ℝ))
    (hpieceAt : ∀ (m : Fin K_p) (s : Fin (S_max + 1)),
      match pieceAt m s with
      | some i => ∀ u ∈ (D_k m : Set ℝ), (p.val : ℝ) ^ s.val * u ∈ (fsp.part.piece i : Set ℝ)
      | none => ∀ u ∈ (D_k m : Set ℝ), ∀ i : Fin fsp.N_part, (p.val : ℝ) ^ s.val * u ∉ (fsp.part.piece i : Set ℝ)) :
    let hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
    let B : Fin K_p × Fin (S_max + 1) → Band :=
      fun x => (D_k x.1).scale ((p.val : ℝ) ^ x.2.val) (pow_pos hp_pos x.2.val)
    let a_m : Fin K_p × Fin (S_max + 1) → ℕ := fun x => (pieceAt x.1 x.2).elim 0 fsp.aNat
    let S₁ : Finset (Fin K_p × Fin (S_max + 1)) := Finset.univ.filter fun x => a_m x = 1 ∧ (B x).lo < spec.bands.a₂
    let S₂ : Finset (Fin K_p × Fin (S_max + 1)) := Finset.univ.filter fun x => a_m x = 2
    let S₃ : Finset (Fin K_p × Fin (S_max + 1)) := Finset.univ.filter fun x => a_m x = 1 ∧ spec.bands.b₂ ≤ (B x).lo
    (Set.univ : Set (Fin K_p × Fin (S_max + 1))).PairwiseDisjoint (fun x => (B x : Set ℝ)) ∧
    ((⋃ x ∈ S₁, (B x : Set ℝ)) = Set.Ico spec.bands.a₁ spec.bands.a₂) ∧
    ((⋃ x ∈ S₂, (B x : Set ℝ)) = Set.Ico spec.bands.a₂ spec.bands.b₂) ∧
    ((⋃ x ∈ S₃, (B x : Set ℝ)) = Set.Ico spec.bands.b₂ spec.bands.b₁) ∧
    (∀ x : Fin K_p × Fin (S_max + 1), a_m x = 1 → x ∈ S₁ ∨ x ∈ S₃) ∧
    Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ := by
  intro hp_pos B a_m S₁ S₂ S₃
  have hB_mem : ∀ x z, z ∈ (B x : Set ℝ) ↔ z / (p.val : ℝ) ^ x.2.val ∈ (D_k x.1 : Set ℝ) := fun x z => by
    have hps : (0 : ℝ) < (p.val : ℝ) ^ x.2.val := pow_pos hp_pos x.2.val
    show (p.val : ℝ) ^ x.2.val * (D_k x.1).lo ≤ z ∧ z < (p.val : ℝ) ^ x.2.val * (D_k x.1).hi ↔
      (D_k x.1).lo ≤ z / (p.val : ℝ) ^ x.2.val ∧ z / (p.val : ℝ) ^ x.2.val < (D_k x.1).hi
    rw [le_div_iff₀ hps, div_lt_iff₀ hps, mul_comm (D_k x.1).lo, mul_comm (D_k x.1).hi]
  have hDk_sub_D0 : ∀ m : Fin K_p, (D_k m : Set ℝ) ⊆ (D₀ : Set ℝ) := fun m => by
    rw [← hD_union]; exact Set.subset_iUnion (fun m' => (D_k m' : Set ℝ)) m
  have hdisj : (Set.univ : Set (Fin K_p × Fin (S_max + 1))).PairwiseDisjoint (fun x => (B x : Set ℝ)) := by
    intro x _ y _ hxy
    change Disjoint (B x : Set ℝ) (B y : Set ℝ)
    rw [Set.disjoint_left]
    intro z hzx hzy
    have hux : z / (p.val : ℝ) ^ x.2.val ∈ (D_k x.1 : Set ℝ) := (hB_mem x z).mp hzx
    have huy : z / (p.val : ℝ) ^ y.2.val ∈ (D_k y.1 : Set ℝ) := (hB_mem y z).mp hzy
    have hux0 := hDk_sub_D0 x.1 hux
    have huy0 := hDk_sub_D0 y.1 huy
    have hps_eq : x.2 = y.2 := by
      by_contra hne
      have hlt_or : x.2.val < y.2.val ∨ y.2.val < x.2.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
      have hper : D₀.hi = (p.val : ℝ) * D₀.lo := hD₀
      have hp1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
      rcases hlt_or with hlt | hlt
      · have h1 : z < (p.val : ℝ) ^ x.2.val * D₀.hi := (div_lt_iff₀ (pow_pos hp_pos _)).mp hux0.2 |>.trans_eq (mul_comm _ _)
        have h2 : (p.val : ℝ) ^ y.2.val * D₀.lo ≤ z := by
          have := (le_div_iff₀ (pow_pos hp_pos _)).mp huy0.1; linarith
        have h3 : (p.val : ℝ) ^ (x.2.val + 1) ≤ (p.val : ℝ) ^ y.2.val :=
          pow_le_pow_right₀ hp1 hlt
        have h4 : (p.val : ℝ) ^ x.2.val * D₀.hi = (p.val : ℝ) ^ (x.2.val + 1) * D₀.lo := by
          rw [hper, pow_succ]; ring
        have h5 : (p.val : ℝ) ^ (x.2.val + 1) * D₀.lo ≤ (p.val : ℝ) ^ y.2.val * D₀.lo :=
          mul_le_mul_of_nonneg_right h3 D₀.pos.le
        linarith
      · have h1 : z < (p.val : ℝ) ^ y.2.val * D₀.hi := (div_lt_iff₀ (pow_pos hp_pos _)).mp huy0.2 |>.trans_eq (mul_comm _ _)
        have h2 : (p.val : ℝ) ^ x.2.val * D₀.lo ≤ z := by
          have := (le_div_iff₀ (pow_pos hp_pos _)).mp hux0.1; linarith
        have h3 : (p.val : ℝ) ^ (y.2.val + 1) ≤ (p.val : ℝ) ^ x.2.val :=
          pow_le_pow_right₀ hp1 hlt
        have h4 : (p.val : ℝ) ^ y.2.val * D₀.hi = (p.val : ℝ) ^ (y.2.val + 1) * D₀.lo := by
          rw [hper, pow_succ]; ring
        have h5 : (p.val : ℝ) ^ (y.2.val + 1) * D₀.lo ≤ (p.val : ℝ) ^ x.2.val * D₀.lo :=
          mul_le_mul_of_nonneg_right h3 D₀.pos.le
        linarith
    have hm_ne : x.1 ≠ y.1 := fun hm => hxy (Prod.ext hm hps_eq)
    rw [hps_eq] at hux
    exact Set.disjoint_left.mp (hD_disj hm_ne) hux huy
  have ha_on_B : ∀ x z, z ∈ (B x : Set ℝ) → spec.bands.aProfile z = (a_m x : ℝ) := fun x z hz => by
    have hu := (hB_mem x z).mp hz
    have hps_ne : ((p.val : ℝ) ^ x.2.val) ≠ 0 := (pow_pos hp_pos x.2.val).ne'
    have hmul : (p.val : ℝ) ^ x.2.val * (z / (p.val : ℝ) ^ x.2.val) = z := mul_div_cancel₀ z hps_ne
    have hp := hpieceAt x.1 x.2
    dsimp only [a_m]
    cases hopt : pieceAt x.1 x.2 with
    | none =>
      rw [hopt] at hp
      have hout : ∀ i, z ∉ (fsp.part.piece i : Set ℝ) := fun i => by
        have := hp _ hu i; rwa [hmul] at this
      rw [fsp.ha_out z hout]; simp
    | some i =>
      rw [hopt] at hp
      have hin : z ∈ (fsp.part.piece i : Set ℝ) := by
        have := hp _ hu; rwa [hmul] at this
      rw [fsp.ha_on i z hin]; simp
  have ha_val_I1 : ∀ z ∈ Set.Ico spec.bands.a₁ spec.bands.a₂, spec.bands.aProfile z = 1 := fun z hz => by
    unfold NestedTwoBand.aProfile
    have hI : z ∈ Set.Ico spec.bands.a₁ spec.bands.b₁ := ⟨hz.1, lt_of_lt_of_le hz.2 (spec.bands.h22.trans spec.bands.h21)⟩
    have hJ : z ∉ Set.Ico spec.bands.a₂ spec.bands.b₂ := fun h => by linarith [hz.2, h.1]
    simp [hI, hJ]
  have ha_val_I2 : ∀ z ∈ Set.Ico spec.bands.a₂ spec.bands.b₂, spec.bands.aProfile z = 2 := fun z hz => by
    unfold NestedTwoBand.aProfile
    have hI : z ∈ Set.Ico spec.bands.a₁ spec.bands.b₁ := ⟨spec.bands.h12.trans hz.1, lt_of_lt_of_le hz.2 spec.bands.h21⟩
    simp [hI, hz]; norm_num
  have ha_val_I3 : ∀ z ∈ Set.Ico spec.bands.b₂ spec.bands.b₁, spec.bands.aProfile z = 1 := fun z hz => by
    unfold NestedTwoBand.aProfile
    have hI : z ∈ Set.Ico spec.bands.a₁ spec.bands.b₁ := ⟨(spec.bands.h12.trans spec.bands.h22).trans hz.1, hz.2⟩
    have hJ : z ∉ Set.Ico spec.bands.a₂ spec.bands.b₂ := fun h => by linarith [hz.1, h.2]
    simp [hI, hJ]
  have ha_mem_iff : ∀ z : ℝ,
      (spec.bands.aProfile z = 1 ↔ z ∈ Set.Ico spec.bands.a₁ spec.bands.a₂ ∨ z ∈ Set.Ico spec.bands.b₂ spec.bands.b₁) ∧
      (spec.bands.aProfile z = 2 ↔ z ∈ Set.Ico spec.bands.a₂ spec.bands.b₂) := fun z => by
    by_cases hI : z ∈ Set.Ico spec.bands.a₁ spec.bands.b₁
    · by_cases hJ : z ∈ Set.Ico spec.bands.a₂ spec.bands.b₂
      · have h2 := ha_val_I2 z hJ
        refine ⟨⟨fun h1 => by linarith, ?_⟩, ⟨fun _ => hJ, fun _ => h2⟩⟩
        rintro (h1 | h3)
        · linarith [hJ.1, h1.2]
        · linarith [hJ.2, h3.1]
      · have h13 : z ∈ Set.Ico spec.bands.a₁ spec.bands.a₂ ∨ z ∈ Set.Ico spec.bands.b₂ spec.bands.b₁ := by
          simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hI hJ ⊢
          rcases hJ with hlt | hge
          · exact Or.inl ⟨hI.1, hlt⟩
          · exact Or.inr ⟨hge, hI.2⟩
        have h1 : spec.bands.aProfile z = 1 := h13.elim (ha_val_I1 z) (ha_val_I3 z)
        exact ⟨⟨fun _ => h13, fun _ => h1⟩, ⟨fun h2 => by linarith, fun h => (hJ h).elim⟩⟩
    · have h0 := spec.bands.aProfile_eq_zero_of_not_mem_I hI
      refine ⟨⟨fun h1 => by linarith, ?_⟩, ⟨fun h2 => by linarith, ?_⟩⟩
      · rintro (h1 | h3)
        · exact (hI ⟨h1.1, lt_of_lt_of_le h1.2 (spec.bands.h22.trans spec.bands.h21)⟩).elim
        · exact (hI ⟨(spec.bands.h12.trans spec.bands.h22).trans h3.1, h3.2⟩).elim
      · intro h2; exact (hI ⟨spec.bands.h12.trans h2.1, lt_of_lt_of_le h2.2 spec.bands.h21⟩).elim
  have hcover : ∀ z ∈ Set.Ico spec.bands.a₁ spec.bands.b₁, ∃ x : Fin K_p × Fin (S_max + 1), z ∈ (B x : Set ℝ) := by
    intro z hz
    have ha_pos : spec.bands.aProfile z ≠ 0 := by
      unfold NestedTwoBand.aProfile
      have h1 : Set.indicator (Set.Ico spec.bands.a₁ spec.bands.b₁) (fun _ => (1 : ℝ)) z = 1 :=
        Set.indicator_of_mem hz _
      have h2 : 0 ≤ Set.indicator (Set.Ico spec.bands.a₂ spec.bands.b₂) (fun _ => (1 : ℝ)) z :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) z
      linarith
    have hex_i : ∃ i : Fin fsp.N_part, z ∈ (fsp.part.piece i : Set ℝ) := by
      by_contra hnot; push Not at hnot
      exact ha_pos (fsp.ha_out z hnot)
    obtain ⟨i, hi⟩ := hex_i
    have hz_ge : D₀.lo ≤ z := D₀.lt.le.trans (hD₀_le.trans ((fsp.hbounds i).1.trans hi.1))
    obtain ⟨s, hs⟩ := exists_period_shift_mem hD₀ hz_ge
    rw [← hD_union, Set.mem_iUnion] at hs
    obtain ⟨m, hm⟩ := hs
    have hs_le : s ≤ S_max := by
      by_contra hgt
      have hnot := hgt_Smax m s (not_le.mp hgt) (z / (p.val : ℝ) ^ s) hm i
      rw [mul_div_cancel₀ z (pow_pos hp_pos s).ne'] at hnot
      exact hnot hi
    exact ⟨(m, ⟨s, Nat.lt_succ_of_le hs_le⟩), (hB_mem (m, ⟨s, Nat.lt_succ_of_le hs_le⟩) z).mpr hm⟩
  -- For any `x` with `a_m x = 1`, `B x` lies inside one `fsp.part.piece i`, which by `fsp.hmark_I1`/`I3`
  -- lies entirely inside `[a₁, a₂)` or entirely inside `[b₂, b₁)` (even when `a₂ = b₂`).
  have hB_one_dich : ∀ x, a_m x = 1 → (B x : Set ℝ) ⊆ Set.Ico spec.bands.a₁ spec.bands.a₂ ∨
      (B x : Set ℝ) ⊆ Set.Ico spec.bands.b₂ spec.bands.b₁ := by
    intro x hax
    have hpi : ∃ i : Fin fsp.N_part, pieceAt x.1 x.2 = some i := by
      cases hopt : pieceAt x.1 x.2 with
      | none => simp [a_m, hopt] at hax
      | some i => exact ⟨i, rfl⟩
    obtain ⟨i, hi_eq⟩ := hpi
    have hB_sub_piece : (B x : Set ℝ) ⊆ (fsp.part.piece i : Set ℝ) := by
      intro z hz
      have hu := (hB_mem x z).mp hz
      have hps_ne : ((p.val : ℝ) ^ x.2.val) ≠ 0 := (pow_pos hp_pos x.2.val).ne'
      have hp := hpieceAt x.1 x.2
      rw [hi_eq] at hp
      have hin := hp _ hu
      rwa [mul_div_cancel₀ z hps_ne] at hin
    have hlo_mem : (B x).lo ∈ (B x : Set ℝ) := ⟨le_rfl, (B x).lt⟩
    have hlo_piece : (B x).lo ∈ (fsp.part.piece i : Set ℝ) := hB_sub_piece hlo_mem
    have hlo_a : spec.bands.aProfile (B x).lo = 1 := by rw [ha_on_B x _ hlo_mem, hax]; norm_num
    rcases (ha_mem_iff (B x).lo).1.mp hlo_a with h1 | h3
    · left
      rcases fsp.hmark_I1 i with ⟨hlo_i, hhi_i⟩ | hhi_le | hlo_ge
      · exact hB_sub_piece.trans (fun z hz => ⟨hlo_i.trans hz.1, hz.2.trans_le hhi_i⟩)
      · exfalso; linarith [hlo_piece.2, hhi_le, h1.1]
      · exfalso; linarith [hlo_piece.1, hlo_ge, h1.2]
    · right
      rcases fsp.hmark_I3 i with ⟨hlo_i, hhi_i⟩ | hhi_le | hlo_ge
      · exact hB_sub_piece.trans (fun z hz => ⟨hlo_i.trans hz.1, hz.2.trans_le hhi_i⟩)
      · exfalso; linarith [hlo_piece.2, hhi_le, h3.1]
      · exfalso; linarith [hlo_piece.1, hlo_ge, h3.2]
  have hU1 : (⋃ x ∈ S₁, (B x : Set ℝ)) = Set.Ico spec.bands.a₁ spec.bands.a₂ := by
    ext z
    simp only [Set.mem_iUnion, exists_prop, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hax, hlo⟩, hzx⟩
      rcases hB_one_dich x hax with hsub | hsub
      · exact hsub hzx
      · exfalso
        have := hsub ⟨le_rfl, (B x).lt⟩
        linarith [this.1, spec.bands.h22]
    · intro hz
      obtain ⟨x, hzx⟩ := hcover z ⟨hz.1, lt_of_lt_of_le hz.2 (spec.bands.h22.trans spec.bands.h21)⟩
      have hax : a_m x = 1 := by
        have h1 : (a_m x : ℝ) = 1 := (ha_on_B x z hzx).symm.trans (ha_val_I1 z hz)
        exact_mod_cast h1
      refine ⟨x, ⟨hax, ?_⟩, hzx⟩
      exact lt_of_le_of_lt hzx.1 hz.2
  have hU2 : (⋃ x ∈ S₂, (B x : Set ℝ)) = Set.Ico spec.bands.a₂ spec.bands.b₂ := by
    ext z
    simp only [Set.mem_iUnion, exists_prop, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hax, hzx⟩
      have h2 : spec.bands.aProfile z = 2 := by rw [ha_on_B x z hzx, hax]; norm_num
      exact (ha_mem_iff z).2.mp h2
    · intro hz
      obtain ⟨x, hzx⟩ := hcover z ⟨spec.bands.h12.trans hz.1, lt_of_lt_of_le hz.2 spec.bands.h21⟩
      have hax : a_m x = 2 := by
        have h2 : (a_m x : ℝ) = 2 := (ha_on_B x z hzx).symm.trans (ha_val_I2 z hz)
        exact_mod_cast h2
      exact ⟨x, hax, hzx⟩
  have hU3 : (⋃ x ∈ S₃, (B x : Set ℝ)) = Set.Ico spec.bands.b₂ spec.bands.b₁ := by
    ext z
    simp only [Set.mem_iUnion, exists_prop, S₃, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hax, hlo⟩, hzx⟩
      rcases hB_one_dich x hax with hsub | hsub
      · exfalso
        have := hsub ⟨le_rfl, (B x).lt⟩
        linarith [this.2, spec.bands.h22]
      · exact hsub hzx
    · intro hz
      obtain ⟨x, hzx⟩ := hcover z ⟨(spec.bands.h12.trans spec.bands.h22).trans hz.1, hz.2⟩
      have hax : a_m x = 1 := by
        have h1 : (a_m x : ℝ) = 1 := (ha_on_B x z hzx).symm.trans (ha_val_I3 z hz)
        exact_mod_cast h1
      refine ⟨x, ⟨hax, ?_⟩, hzx⟩
      rcases hB_one_dich x hax with hsub | hsub
      · exfalso; linarith [(hsub hzx).2, hz.1, spec.bands.h22]
      · exact (hsub ⟨le_rfl, (B x).lt⟩).1
  refine ⟨hdisj, hU1, hU2, hU3, ?_, ?_, ?_, ?_⟩
  · intro x hax
    rcases hB_one_dich x hax with hsub | hsub
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hax, (hsub ⟨le_rfl, (B x).lt⟩).2⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hax, (hsub ⟨le_rfl, (B x).lt⟩).1⟩)
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [S₁, S₂, Finset.mem_filter] at hx1 hx2; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx3
    simp only [S₁, S₃, Finset.mem_filter] at hx1 hx3; linarith [spec.bands.h22]
  · rw [Finset.disjoint_left]; intro x hx2 hx3
    simp only [S₂, S₃, Finset.mem_filter] at hx2 hx3; omega

/-- **Symmetric-Block Local Volume Bridge on `pf.V_set` (`localColength_symBlock_ge_D_v_sym`):**
at every place `v ∈ pf.V_set`, assuming `pf.X.qSqInt` matches the squared-order slot integral
`(∑ k_idx, R2_slot pf.F_data (symTargetProfile ... k_idx)) / card G`, the integrated `C`-scaled
symmetric leading local colength (minus the `C`-scaling shift) is at least `pf.X.D_v_sym ⟨v, hv⟩`! -/
theorem localColength_symBlock_ge_D_v_sym {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M)) (hv : v ∈ pf.V_set)
    (hqSq : (Fintype.card pf.F_data.G : ℝ) * pf.X.qSqInt =
      ∑ k_idx : Fin (2 * pf.m + 1),
        R2_slot pf.F_data (symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx))
    {C : ℕ} (hC : 0 < C)
    (hclear : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (D₀ : Band) (hD₀ : Period v.resPrime D₀) (hD₀_le : D₀.hi ≤ fsp.u_min)
    {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ m : Fin K_p, (D_k m : Set ℝ)) = (D₀ : Set ℝ))
    (hgt_Smax : ∀ (m : Fin K_p) (s : ℕ), S_max < s →
      ∀ u ∈ (D_k m : Set ℝ), ∀ i : Fin fsp.N_part, (v.resPrime.val : ℝ) ^ s * u ∉ (fsp.part.piece i : Set ℝ))
    (hpieceAt : ∀ (m : Fin K_p) (s : Fin (S_max + 1)),
      match pieceAt m s with
      | some i => ∀ u ∈ (D_k m : Set ℝ), (v.resPrime.val : ℝ) ^ s.val * u ∈ (fsp.part.piece i : Set ℝ)
      | none => ∀ u ∈ (D_k m : Set ℝ), ∀ i : Fin fsp.N_part, (v.resPrime.val : ℝ) ^ s.val * u ∉ (fsp.part.piece i : Set ℝ))
    (hfold_width : ∀ f : Fin fsp.N_part → ℝ,
      ∑ m : Fin K_p, (D_k m).width *
          ∑ s : Fin (S_max + 1), ((v.resPrime.val : ℝ) ^ s.val)⁻¹ * (pieceAt m s).elim 0 f =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).width * f i) :
    pf.X.D_v_sym ⟨v, hv⟩ ≤
      (∑ m : Fin K_p, ∫ u in (D_k m : Set ℝ),
        localColength (symLeadReq fsp v hclear pieceAt m)
          (symLeadReq_indep fsp v hC hclear pieceAt m)
          (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
          u⁻¹ ∂logHaar) -
      (valDomainOC v.resPrime).val (C : OC v.resPrime) *
        ∑ m : Fin K_p, (D_k m).width *
          ∑ x : (Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
            ((symLeadReq fsp v hclear pieceAt m).order x : ℝ) *
              ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear pieceAt m).slot x).1)⁻¹ := by
  let F := fontaineModel v.resPrime
  let v₀ : FinPlace (spec.base.K₀) := v.comap (embK₀ToEM spec.base pf.M)
  let Fl := spec.placeFlag v₀
  let w_v : ℝ := spec.placeWeight v₀
  let σ_E : EM spec.base pf.M →+* ℂ_[v.resPrime] := (algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding
  let σ_0 : spec.base.K₀ →+* ℂ_[v.resPrime] := σ_E.comp (embK₀ToEM spec.base pf.M)
  have hσ_E_norm : ∀ x : EM spec.base pf.M, ‖σ_E x‖ = v.abv x := fun x => by
    dsimp only [σ_E]
    rw [RingHom.comp_apply, ← PadicComplex.coe_eq, PadicComplex.norm_extends v.resPrime.val, FinPlace.norm_embedding]
  have hσ_0_norm : ∀ x : spec.base.K₀, ‖σ_0 x‖ = v₀.abv x := fun x => by
    dsimp only [σ_0, v₀]
    rw [RingHom.comp_apply, hσ_E_norm, FinPlace.abv_comap]
  have hfw_eq : ∀ (u : ℝ) (k_idx : Fin (2 * pf.m + 1)),
      u * (frameSymBlock fsp).flagWeights v k_idx =
        ((pf.m : ℝ) - (k_idx.val : ℝ)) * (u * w_v) := fun u k_idx => by
    dsimp only [frameSymBlock, AdmissibleBlock.flagWeights, frameSymData]
    rw [ite_eq_left hv, ite_eq_left hv]
    push_cast; ring
  let M_v : Matrix (Fin 2) (Fin 2) (EM spec.base pf.M) :=
    markMatEM spec pf.M * ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)))⁻¹
  have hM_det : M_v.det = 1 :=
    det_mul_inv_int_eq_one (flagMatZ pf v) (flagMatZ_det pf v) (markMatEM spec pf.M) (markMatEM_det spec pf.M)
  -- Identify row 0 of `M_v` with `(embE0ToEM (Fl.pivot (spec.markP)), embE0ToEM (Fl.cross (spec.markP)))`!
  have hMv_row0 : M_v 0 0 = embK₀ToEM spec.base pf.M (Fl.pivot (spec.markP)) ∧
      M_v 0 1 = embK₀ToEM spec.base pf.M (Fl.cross (spec.markP)) := by
    have hF_eq : (flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)) =
        !![(Fl.α 0 : EM spec.base pf.M), (Fl.α 1 : EM spec.base pf.M); (Fl.β 0 : EM spec.base pf.M), (Fl.β 1 : EM spec.base pf.M)] := by
      rw [flagMatZ_map_eq_flagMatEM pf hv]; rfl
    have hFinv : ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)))⁻¹ =
        !![(Fl.β 1 : EM spec.base pf.M), -(Fl.α 1 : EM spec.base pf.M); -(Fl.β 0 : EM spec.base pf.M), (Fl.α 0 : EM spec.base pf.M)] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hF_eq]
      have hd : (Fl.α 0 : EM spec.base pf.M) * (Fl.β 1 : EM spec.base pf.M) - (Fl.α 1 : EM spec.base pf.M) * (Fl.β 0 : EM spec.base pf.M) = 1 :=
        Fl.det_cast (EM spec.base pf.M)
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hd
      · ring
      · ring
      · linear_combination hd
    dsimp only [M_v]
    rw [hFinv]
    constructor
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, markMatEM_row0, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, UnimodFlag.pivot,
        map_sub, map_mul, map_intCast]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, markMatEM_row0, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, UnimodFlag.cross,
        map_sub, map_mul, map_intCast]
      ring
  have hpiv_ne : Fl.pivot spec.markP ≠ 0 := spec.hplaceSlope_pivot_ne v₀
  have hslope_abv : v₀.abv (Fl.slope spec.markP) ≤ 1 := spec.hplaceSlope_integral v₀
  have hslope_c : Fl.slope spec.markP = 0 ∨ spec.placeC v₀ ≤ -Real.log (v₀.abv (Fl.slope spec.markP)) :=
    spec.hplaceSlope_contact v₀
  have hnorm_le : ‖σ_E (M_v 0 1)‖ ≤ ‖σ_E (M_v 0 0)‖ := by
    rw [hMv_row0.1, hMv_row0.2, hσ_E_norm, hσ_E_norm,
      ← FinPlace.abv_comap, ← FinPlace.abv_comap]
    have h1 : Fl.cross (spec.markP) = Fl.pivot (spec.markP) * Fl.slope (spec.markP) :=
      (mul_div_cancel₀ _ hpiv_ne).symm
    rw [h1, map_mul]
    exact mul_le_of_le_one_right (v₀.abv.nonneg _) hslope_abv
  have hratio_eq : M_v 0 1 / M_v 0 0 = embK₀ToEM spec.base pf.M (Fl.slope (spec.markP)) := by
    rw [hMv_row0.1, hMv_row0.2, UnimodFlag.slope, map_div₀]
  have hmax_abv : max ‖σ_E (M_v 0 0)‖ ‖σ_E (M_v 0 1)‖ =
      max (v.abv (markPE spec pf.M 0)) (v.abv (markPE spec pf.M 1)) := by
    rw [max_eq_left hnorm_le, hMv_row0.1, hσ_E_norm, ← FinPlace.abv_comap,
      ← Fl.max_abv_eq_pivot v₀ hpiv_ne hslope_abv, FinPlace.abv_comap, FinPlace.abv_comap]
    rfl
  -- Step 1: Rewrite the LHS of the desired inequality (the RHS of `≤`) using `localColength_symLeadReq_formula`
  -- integrated against `u⁻¹ ∂logHaar` over each `D_k m`!
  let a_m (m : Fin K_p) : Fin (S_max + 1) → ℕ := fun s => (pieceAt m s).elim 0 fsp.aNat
  let t_m (m : Fin K_p) : Fin (S_max + 1) → ℕ := fun s => (pieceAt m s).elim 0 fsp.tNat
  have ha_m_le2 : ∀ m s, a_m m s ≤ 2 := fun m s => by
    dsimp only [a_m]; cases pieceAt m s with
    | none => simp
    | some i => exact fsp.haNat_le_2 i
  have hpiece_eq : ∀ m : Fin K_p,
      (∫ u in (D_k m : Set ℝ),
        localColength (symLeadReq fsp v hclear pieceAt m)
          (symLeadReq_indep fsp v hC hclear pieceAt m)
          (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
          u⁻¹ ∂logHaar) -
      (valDomainOC v.resPrime).val (C : OC v.resPrime) * (D_k m).width *
        (∑ x : (Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
          ((symLeadReq fsp v hclear pieceAt m).order x : ℝ) *
            ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear pieceAt m).slot x).1)⁻¹) =
      (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
        ((dynkinIndex (2 * pf.m) : ℝ) *
          ((∫ u in (D_k m).lo..(D_k m).hi,
              realWeightedPivotSum F
                (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
                  (flagMatZ pf v) (flagMatZ_det pf v)
                  (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m))
                ![u * w_v / 2, -(u * w_v / 2)] / u ^ 2) -
            (1 / 2 : ℝ) * (D_k m).width * slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (a_m m)) +
          (symRank (2 * pf.m) : ℝ) * (D_k m).width *
            slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (fun s => 2 * pf.m * t_m m s)) +
      ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * differentVal v.resPrime (EM spec.base pf.M) / 2) * (D_k m).width *
        ∑ sk : Fin (S_max + 1) × Fin (2 * pf.m + 1),
          ((pf.m * (2 * t_m m sk.1 - a_m m sk.1) + (2 * pf.m - sk.2.val) * a_m m sk.1 : ℕ) : ℝ) ^ 2 *
            ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹ := by
    intro m
    let sys2 := rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
      (flagMatZ pf v) (flagMatZ_det pf v)
      (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m)
    let C_clear_m : ℝ := (valDomainOC v.resPrime).val (C : OC v.resPrime) *
      ∑ x : (Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
        ((symLeadReq fsp v hclear pieceAt m).order x : ℝ) *
          ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear pieceAt m).slot x).1)⁻¹
    let C_const_m : ℝ :=
      (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
        ((dynkinIndex (2 * pf.m) : ℝ) * (-(1 / 2 : ℝ) * slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (a_m m)) +
          (symRank (2 * pf.m) : ℝ) * slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (fun s => 2 * pf.m * t_m m s)) +
      ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * differentVal v.resPrime (EM spec.base pf.M) / 2) *
        ∑ sk : Fin (S_max + 1) × Fin (2 * pf.m + 1),
          ((pf.m * (2 * t_m m sk.1 - a_m m sk.1) + (2 * pf.m - sk.2.val) * a_m m sk.1 : ℕ) : ℝ) ^ 2 *
            ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹
    let g_r2 : ℝ → ℝ := fun u => realWeightedPivotSum F sys2 ![u * w_v / 2, -(u * w_v / 2)]
    have hg_cont : Continuous g_r2 := by
      refine (realWeightedPivotSum_continuous F sys2).comp (continuous_pi fun j => ?_)
      fin_cases j
      · exact (continuous_id.mul continuous_const).div_const 2
      · exact ((continuous_id.mul continuous_const).div_const 2).neg
    have hpt : ∀ u : ℝ,
        localColength (symLeadReq fsp v hclear pieceAt m)
          (symLeadReq_indep fsp v hC hclear pieceAt m)
          (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) =
        ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * (dynkinIndex (2 * pf.m) : ℝ)) * g_r2 u +
          (C_const_m + C_clear_m) := fun u => by
      have hf := localColength_symLeadReq_formula fsp v hC hclear pieceAt m (u * w_v)
      have hsh : (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) =
          fun k_idx => ((pf.m : ℝ) - (k_idx.val : ℝ)) * (u * w_v) := funext (hfw_eq u)
      have hlc : localColength (symLeadReq fsp v hclear pieceAt m)
            (symLeadReq_indep fsp v hC hclear pieceAt m)
            (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) =
          localColength (symLeadReq fsp v hclear pieceAt m)
            (symLeadReq_indep fsp v hC hclear pieceAt m)
            (fun k_idx => ((pf.m : ℝ) - (k_idx.val : ℝ)) * (u * w_v)) := by
        congr 1
      rw [hlc]
      dsimp only [g_r2, sys2, C_const_m, C_clear_m]
      linarith
    have h1 := setIntegral_band_inv_logHaar (D_k m) g_r2 hg_cont.continuousOn
    have hint1 : IntegrableOn (fun u : ℝ => ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * (dynkinIndex (2 * pf.m) : ℝ)) * (g_r2 u * u⁻¹))
        (D_k m : Set ℝ) logHaar := h1.1.const_mul _
    have hint2 : IntegrableOn (fun u : ℝ => (C_const_m + C_clear_m) * u⁻¹) (D_k m : Set ℝ) logHaar :=
      (D_k m).integrable_inv.const_mul _
    have hfun_eq : (fun u : ℝ =>
        localColength (symLeadReq fsp v hclear pieceAt m)
          (symLeadReq_indep fsp v hC hclear pieceAt m)
          (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) * u⁻¹) =
        fun u : ℝ =>
          ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * (dynkinIndex (2 * pf.m) : ℝ)) * (g_r2 u * u⁻¹) +
          (C_const_m + C_clear_m) * u⁻¹ := by
      ext u; rw [hpt u]; ring
    rw [hfun_eq, MeasureTheory.integral_add hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h1.2, (D_k m).integral_inv]
    dsimp only [g_r2, sys2, C_const_m, C_clear_m]
    ring
  -- Sum `hpiece_eq` over `m : Fin K_p`!
  have hsum_piece :
      (∑ m : Fin K_p, ∫ u in (D_k m : Set ℝ),
        localColength (symLeadReq fsp v hclear pieceAt m)
          (symLeadReq_indep fsp v hC hclear pieceAt m)
          (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
          u⁻¹ ∂logHaar) -
      (valDomainOC v.resPrime).val (C : OC v.resPrime) *
        ∑ m : Fin K_p, (D_k m).width *
          ∑ x : (Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
            ((symLeadReq fsp v hclear pieceAt m).order x : ℝ) *
              ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear pieceAt m).slot x).1)⁻¹ =
      (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
        ((dynkinIndex (2 * pf.m) : ℝ) *
          ((∑ m : Fin K_p, ∫ u in (D_k m).lo..(D_k m).hi,
              realWeightedPivotSum F
                (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
                  (flagMatZ pf v) (flagMatZ_det pf v)
                  (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m))
                ![u * w_v / 2, -(u * w_v / 2)] / u ^ 2) -
            (1 / 2 : ℝ) * C_p0 v.resPrime.val spec.bands.aProfile) +
          (symRank (2 * pf.m) : ℝ) * C_p0 v.resPrime.val (fun u => (2 * pf.m : ℝ) * (pf.q.t u : ℝ))) +
      ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * differentVal v.resPrime (EM spec.base pf.M) / 2) * pf.X.qSqInt := by
    have hsplit : (∑ m : Fin K_p, ∫ u in (D_k m : Set ℝ),
        localColength (symLeadReq fsp v hclear pieceAt m)
          (symLeadReq_indep fsp v hC hclear pieceAt m)
          (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
          u⁻¹ ∂logHaar) -
        (valDomainOC v.resPrime).val (C : OC v.resPrime) *
          ∑ m : Fin K_p, (D_k m).width *
            ∑ x : (Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
              ((symLeadReq fsp v hclear pieceAt m).order x : ℝ) *
                ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear pieceAt m).slot x).1)⁻¹ =
        ∑ m : Fin K_p,
          ((∫ u in (D_k m : Set ℝ),
            localColength (symLeadReq fsp v hclear pieceAt m)
              (symLeadReq_indep fsp v hC hclear pieceAt m)
              (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
              u⁻¹ ∂logHaar) -
          (valDomainOC v.resPrime).val (C : OC v.resPrime) * (D_k m).width *
            ∑ x : (Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
              ((symLeadReq fsp v hclear pieceAt m).order x : ℝ) *
                ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear pieceAt m).slot x).1)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit]
    simp_rw [hpiece_eq]
    -- Fold `slotPairContactA` for `a_m` and `2*m*t_m` via `slotPairContactA_period_folded`, and fold `qSqInt`!
    have hCa : ∑ m : Fin K_p, (D_k m).width *
        slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (a_m m) = C_p0 v.resPrime.val spec.bands.aProfile :=
      slotPairContactA_period_folded v.resPrime fsp.part fsp.hu_min fsp.hbounds D₀ hD₀ hD₀_le D_k pieceAt
        hD_disj hD_union hgt_Smax
        (fun m s => by have h := hpieceAt m s; cases hEq : pieceAt m s <;> (rw [hEq] at h; exact h))
        spec.bands.aProfile fsp.aNat fsp.ha_on fsp.ha_out
    have hCt : ∑ m : Fin K_p, (D_k m).width *
        slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (fun s => 2 * pf.m * t_m m s) =
        C_p0 v.resPrime.val (fun u => (2 * pf.m : ℝ) * (pf.q.t u : ℝ)) := by
      have heq_f : ∀ m : Fin K_p,
          (fun s : Fin (S_max + 1) => 2 * pf.m * t_m m s) =
            fun s => (pieceAt m s).elim 0 (fun i => 2 * pf.m * fsp.tNat i) := fun m => by
        funext s; dsimp only [t_m]; cases pieceAt m s <;> simp
      simp_rw [heq_f]
      exact slotPairContactA_period_folded v.resPrime fsp.part fsp.hu_min fsp.hbounds D₀ hD₀ hD₀_le D_k pieceAt
        hD_disj hD_union hgt_Smax
        (fun m s => by have h := hpieceAt m s; cases hEq : pieceAt m s <;> (rw [hEq] at h; exact h))
        (fun u => (2 * pf.m : ℝ) * (pf.q.t u : ℝ))
        (fun i => 2 * pf.m * fsp.tNat i)
        (fun i u hu => by rw [fsp.ht_on i u hu]; push_cast; ring)
        (fun u hu => by rw [fsp.ht_out u hu, Nat.cast_zero, mul_zero])
    have hqSq_fold :
        ∑ m : Fin K_p, (D_k m).width *
          ∑ sk : Fin (S_max + 1) × Fin (2 * pf.m + 1),
            ((pf.m * (2 * t_m m sk.1 - a_m m sk.1) + (2 * pf.m - sk.2.val) * a_m m sk.1 : ℕ) : ℝ) ^ 2 *
              ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹ =
        pf.X.qSqInt := by
      have hinner : ∀ m : Fin K_p,
          (∑ sk : Fin (S_max + 1) × Fin (2 * pf.m + 1),
            ((pf.m * (2 * t_m m sk.1 - a_m m sk.1) + (2 * pf.m - sk.2.val) * a_m m sk.1 : ℕ) : ℝ) ^ 2 *
              ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹) =
          ∑ s : Fin (S_max + 1), ((v.resPrime.val : ℝ) ^ s.val)⁻¹ *
            (pieceAt m s).elim 0 (fun i => ∑ k_idx : Fin (2 * pf.m + 1), (fsp.qSymNat i k_idx : ℝ) ^ 2) := fun m => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only []
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        dsimp only [t_m, a_m]
        cases pieceAt m s with
        | none => simp
        | some i =>
          rw [Option.elim_some, Option.elim_some, Option.elim_some]
          rw [← Equiv.sum_comp Fin.revPerm]
          refine Finset.sum_congr rfl fun k_idx _ => ?_
          rw [Fin.revPerm_apply, fsp.hqSym_eq i k_idx, Fin.val_rev]
          congr 2
          congr 1
          congr 1
          have hk := k_idx.isLt
          omega
      simp_rw [hinner]
      rw [hfold_width (fun i => ∑ k_idx : Fin (2 * pf.m + 1), (fsp.qSymNat i k_idx : ℝ) ^ 2)]
      have he_card : Fintype.card pf.F_data.G = Module.finrank ℚ (EM spec.base pf.M) :=
        card_F_G_eq_finrank_EM spec.base pf.hM_prime pf.hM_odd pf.hM_unram
      have he_ne : (Fintype.card pf.F_data.G : ℝ) ≠ 0 := by
        rw [he_card]; exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      exact mul_left_cancel₀ he_ne ((qSqInt_of_R2_slot_eq fsp).trans hqSq.symm)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ m : Fin K_p,
        ((dynkinIndex (2 * pf.m) : ℝ) *
          ((∫ u in (D_k m).lo..(D_k m).hi,
              realWeightedPivotSum F
                (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
                  (flagMatZ pf v) (flagMatZ_det pf v)
                  (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m))
                ![u * w_v / 2, -(u * w_v / 2)] / u ^ 2) -
            (1 / 2 : ℝ) * (D_k m).width * slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (a_m m)) +
          (symRank (2 * pf.m) : ℝ) * (D_k m).width *
            slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (fun s => 2 * pf.m * t_m m s))) =
        (dynkinIndex (2 * pf.m) : ℝ) *
          ((∑ m : Fin K_p, ∫ u in (D_k m).lo..(D_k m).hi,
              realWeightedPivotSum F
                (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
                  (flagMatZ pf v) (flagMatZ_det pf v)
                  (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m))
                ![u * w_v / 2, -(u * w_v / 2)] / u ^ 2) -
            (1 / 2 : ℝ) * C_p0 v.resPrime.val spec.bands.aProfile) +
        (symRank (2 * pf.m) : ℝ) * C_p0 v.resPrime.val (fun u => (2 * pf.m : ℝ) * (pf.q.t u : ℝ)) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [← hCa, ← hCt]
      congr 1
      · congr 1; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    rw [h1]
    have h2 : (∑ m : Fin K_p,
        ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * differentVal v.resPrime (EM spec.base pf.M) / 2) * (D_k m).width *
          ∑ sk : Fin (S_max + 1) × Fin (2 * pf.m + 1),
            ((pf.m * (2 * t_m m sk.1 - a_m m sk.1) + (2 * pf.m - sk.2.val) * a_m m sk.1 : ℕ) : ℝ) ^ 2 *
              ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹) =
        ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * differentVal v.resPrime (EM spec.base pf.M) / 2) * pf.X.qSqInt := by
      rw [← hqSq_fold, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [h2]
  -- Step 2: Separate slots via `rank2Sys_separate_isolatedMark` and bound the integrated
  -- `isolatedMarkSystem` sum from below by `spec.placeW v₀` and the representative correction by `repCorr_v`!
  rw [hsum_piece]
  have hp_pos : (0 : ℝ) < (v.resPrime.val : ℝ) := Nat.cast_pos.mpr v.resPrime.property.pos
  let B : Fin K_p × Fin (S_max + 1) → Band :=
    fun x => (D_k x.1).scale ((v.resPrime.val : ℝ) ^ x.2.val) (pow_pos hp_pos x.2.val)
  let S₁ : Finset (Fin K_p × Fin (S_max + 1)) :=
    Finset.univ.filter fun x => a_m x.1 x.2 = 1 ∧ (B x).lo < spec.bands.a₂
  let S₂ : Finset (Fin K_p × Fin (S_max + 1)) :=
    Finset.univ.filter fun x => a_m x.1 x.2 = 2
  let S₃ : Finset (Fin K_p × Fin (S_max + 1)) :=
    Finset.univ.filter fun x => a_m x.1 x.2 = 1 ∧ spec.bands.b₂ ≤ (B x).lo
  obtain ⟨hB_disj, hU1, hU2, hU3, h1_split, h12_disj, h13_disj, h23_disj⟩ :=
    sym_scaledBands_partition_aProfile fsp v.resPrime D₀ hD₀ hD₀_le D_k pieceAt hD_disj hD_union hgt_Smax hpieceAt
  let tE : EM spec.base pf.M := embK₀ToEM spec.base pf.M (Fl.slope (spec.markP))
  let isoFn (m : Fin K_p) (s : Fin (S_max + 1)) (u : ℝ) : ℝ :=
    realWeightedPivotSum F (isolatedMarkSystem F σ_E (s.val : ℤ) (a_m m s) (ha_m_le2 m s) tE)
      ![u * w_v / 2, -(u * w_v / 2)]
  let rep_m (m : Fin K_p) : ℝ :=
    -∑ s : Fin (S_max + 1), (a_m m s : ℝ) * ((v.resPrime.val : ℝ) ^ s.val)⁻¹ *
      Real.log (max (v.abv (markPE spec pf.M 0)) (v.abv (markPE spec pf.M 1)))
  have hiso_cont : ∀ m s, Continuous (isoFn m s) := fun m s => by
    refine (realWeightedPivotSum_continuous F _).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact (continuous_id.mul continuous_const).div_const 2
    · exact ((continuous_id.mul continuous_const).div_const 2).neg
  have hdiv_sq_int : ∀ {a_lo b_hi : ℝ}, 0 < a_lo → a_lo ≤ b_hi → ∀ {f : ℝ → ℝ}, Continuous f →
      IntervalIntegrable (fun u => f u / u ^ 2) MeasureTheory.volume a_lo b_hi := fun ha hab _ hf => by
    refine (hf.continuousOn.div (continuousOn_pow 2) fun u hu => ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab] at hu
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hu.1).ne'
  -- Step 2a: Pointwise separation on each `D_k m`, integrated over `(D_k m).lo..(D_k m).hi`
  have hsep_int : ∀ m : Fin K_p,
      (∑ s : Fin (S_max + 1), ∫ u in (D_k m).lo..(D_k m).hi, isoFn m s u / u ^ 2) +
        (D_k m).width * rep_m m ≤
      ∫ u in (D_k m).lo..(D_k m).hi,
        realWeightedPivotSum F
          (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
            (flagMatZ pf v) (flagMatZ_det pf v)
            (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m))
          ![u * w_v / 2, -(u * w_v / 2)] / u ^ 2 := by
    intro m
    have hha := (D_k m).pos
    have hhab := (D_k m).lt.le
    have hsum_int :
        (∑ s : Fin (S_max + 1), ∫ u in (D_k m).lo..(D_k m).hi, isoFn m s u / u ^ 2) =
        ∫ u in (D_k m).lo..(D_k m).hi, (∑ s : Fin (S_max + 1), isoFn m s u) / u ^ 2 := by
      rw [← intervalIntegral.integral_finsetSum fun s _ => hdiv_sq_int hha hhab (hiso_cont m s)]
      refine intervalIntegral.integral_congr fun u _ => by rw [Finset.sum_div]
    have hrep_int : (D_k m).width * rep_m m =
        ∫ u in (D_k m).lo..(D_k m).hi, rep_m m / u ^ 2 := by
      have h1 : (fun u : ℝ => rep_m m / u ^ 2) = fun u => rep_m m * ((1 : ℝ) / u ^ 2) := by
        ext u; ring
      rw [h1, intervalIntegral.integral_const_mul]
      change (D_k m).width * rep_m m = rep_m m * intervalMass (D_k m).lo (D_k m).hi
      rw [R_int_eq hha (hha.trans (D_k m).lt)]
      unfold Band.width; ring
    rw [hsum_int, hrep_int, ← intervalIntegral.integral_add
      (hdiv_sq_int hha hhab (continuous_finsetSum _ fun s _ => hiso_cont m s))
      (hdiv_sq_int hha hhab continuous_const)]
    refine intervalIntegral.integral_mono_on hhab
      ((hdiv_sq_int hha hhab (continuous_finsetSum _ fun s _ => hiso_cont m s)).add
        (hdiv_sq_int hha hhab continuous_const))
      (hdiv_sq_int hha hhab ((realWeightedPivotSum_continuous F _).comp (continuous_pi fun j => by
        fin_cases j
        · exact (continuous_id.mul continuous_const).div_const 2
        · exact ((continuous_id.mul continuous_const).div_const 2).neg)))
      fun u _ => ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg u)
    have hsep := (rank2Sys_separate_isolatedMark F σ_E (fun s : Fin (S_max + 1) => (s.val : ℤ))
      (fun _ _ h => Fin.ext (Int.ofNat.inj h))
      (fun _ => M_v) (fun _ => hM_det)
      (a_m m) (fun s => max 1 (a_m m s)) (fun _ => le_max_left 1 _) (fun _ => le_max_right 1 _)
      (ha_m_le2 m) (u * w_v / 2)).1
    have hiso_eq :
        (∑ s : Fin (S_max + 1),
          if ‖σ_E (M_v 0 1)‖ ≤ ‖σ_E (M_v 0 0)‖ then
            realWeightedPivotSum F (isolatedMarkSystem F σ_E (s.val : ℤ) (a_m m s) (ha_m_le2 m s) (M_v 0 1 / M_v 0 0))
              ![u * w_v / 2, -(u * w_v / 2)]
          else
            realWeightedPivotSum F (isolatedMarkSystem F σ_E (s.val : ℤ) (a_m m s) (ha_m_le2 m s) (M_v 0 0 / M_v 0 1))
              ![-(u * w_v / 2), u * w_v / 2]) =
        ∑ s : Fin (S_max + 1), isoFn m s u := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ite_eq_left hnorm_le, hratio_eq]
    have hrep_eq :
        (-∑ s : Fin (S_max + 1), (a_m m s : ℝ) * (v.resPrime.val : ℝ) ^ (-(s.val : ℤ)) *
          Real.log (max ‖σ_E (M_v 0 0)‖ ‖σ_E (M_v 0 1)‖)) = rep_m m := by
      dsimp only [rep_m]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [zpow_neg, zpow_natCast, hmax_abv]
    rw [hiso_eq, hrep_eq] at hsep
    linarith
  -- Step 2b: Evaluate the summed `rep_m` term = `pf.X.repCorr_v ⟨v, hv⟩`!
  have hB_width : ∀ x : Fin K_p × Fin (S_max + 1),
      (D_k x.1).width * ((v.resPrime.val : ℝ) ^ x.2.val)⁻¹ = intervalMass (B x).lo (B x).hi := fun x => by
    rw [R_int_eq (B x).pos ((B x).pos.trans (B x).lt)]
    dsimp only [B, Band.scale, Band.width]
    have hps_ne : ((v.resPrime.val : ℝ) ^ x.2.val) ≠ 0 := (pow_pos hp_pos x.2.val).ne'
    field_simp [hps_ne, (D_k x.1).pos.ne', ((D_k x.1).pos.trans (D_k x.1).lt).ne']
  have hsum_mass : ∀ (S : Finset (Fin K_p × Fin (S_max + 1))) {a_lo b_hi : ℝ},
      0 < a_lo → a_lo ≤ b_hi → (⋃ x ∈ S, (B x : Set ℝ)) = Set.Ico a_lo b_hi →
      ∑ x ∈ S, intervalMass (B x).lo (B x).hi = intervalMass a_lo b_hi := fun S a_lo b_hi ha hab hU => by
    have hcont : ContinuousOn (fun z : ℝ => (1 : ℝ) / z ^ 2) (Set.Icc a_lo b_hi) :=
      continuousOn_const.div (continuousOn_pow 2) fun z hz => pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
    have hint : MeasureTheory.IntegrableOn (fun z : ℝ => (1 : ℝ) / z ^ 2) (Set.Ico a_lo b_hi) MeasureTheory.volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    exact (intervalIntegral_eq_sum_bands S B hab (hB_disj.subset (Set.subset_univ _)) hU hint).symm
  have hrep_total : ∑ m : Fin K_p, (D_k m).width * rep_m m = pf.X.repCorr_v ⟨v, hv⟩ := by
    rw [pf.hX_repCorr ⟨v, hv⟩]
    have hfact : ∑ m : Fin K_p, (D_k m).width * rep_m m =
        -(∑ x : Fin K_p × Fin (S_max + 1), (a_m x.1 x.2 : ℝ) * intervalMass (B x).lo (B x).hi) *
          Real.log (max (v.abv (markPE spec pf.M 0)) (v.abv (markPE spec pf.M 1))) := by
      rw [Fintype.sum_prod_type]
      simp_rw [rep_m, mul_neg, Finset.sum_neg_distrib, neg_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => ?_
      rw [← hB_width (m, s)]; ring
    rw [hfact]
    congr 2
    have hsplit_a :
        (∑ x : Fin K_p × Fin (S_max + 1), (a_m x.1 x.2 : ℝ) * intervalMass (B x).lo (B x).hi) =
        (∑ x ∈ S₁, intervalMass (B x).lo (B x).hi) +
        2 * (∑ x ∈ S₂, intervalMass (B x).lo (B x).hi) +
        (∑ x ∈ S₃, intervalMass (B x).lo (B x).hi) := by
      have hsub : (S₁ ∪ S₂ ∪ S₃ : Finset _) ⊆ Finset.univ := Finset.subset_univ _
      have hzero : ∀ x : Fin K_p × Fin (S_max + 1), x ∉ S₁ ∪ S₂ ∪ S₃ →
          (a_m x.1 x.2 : ℝ) * intervalMass (B x).lo (B x).hi = 0 := fun x hx => by
        have ha0 : a_m x.1 x.2 = 0 := by
          have hle2 := ha_m_le2 x.1 x.2
          by_contra hne
          have h12 : a_m x.1 x.2 = 1 ∨ a_m x.1 x.2 = 2 := by omega
          rcases h12 with h1 | h2
          · rcases h1_split x h1 with hS1 | hS3
            · exact hx (Finset.mem_union_left _ (Finset.mem_union_left _ hS1))
            · exact hx (Finset.mem_union_right _ hS3)
          · exact hx (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)))
        rw [ha0, Nat.cast_zero, zero_mul]
      rw [← Finset.sum_subset hsub (fun x _ hx => hzero x hx),
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13_disj, h23_disj⟩),
        Finset.sum_union h12_disj, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2.1]; norm_num
        · refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]; norm_num
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2.1]; norm_num
    rw [hsplit_a,
      hsum_mass S₁ spec.bands.ha₁ spec.bands.h12 hU1,
      hsum_mass S₂ spec.bands.ha₂ spec.bands.h22 hU2,
      hsum_mass S₃ spec.bands.hb₂ spec.bands.h21 hU3]
    unfold NestedTwoBand.markMass
    rw [R_int_eq spec.bands.ha₁ spec.bands.ha₂, R_int_eq spec.bands.ha₂ spec.bands.hb₂,
      R_int_eq spec.bands.hb₂ spec.bands.hb₁, R_int_eq spec.bands.ha₁ spec.bands.hb₁]
    ring
  -- Step 2c: Bound the summed `isoFn` integrals from below by `spec.placeW v₀`!
  have hiso_total : spec.placeW v₀ ≤
      ∑ m : Fin K_p, ∑ s : Fin (S_max + 1), ∫ u in (D_k m).lo..(D_k m).hi, isoFn m s u / u ^ 2 := by
    have ht_norm : ‖σ_E tE‖ ≤ 1 := by
      change ‖σ_0 (Fl.slope spec.markP)‖ ≤ 1
      rw [hσ_0_norm]; exact hslope_abv
    have hc : σ_E tE = 0 ∨ spec.placeC v₀ ≤ νR (σ_E tE) := by
      rcases hslope_c with h0 | hle
      · exact Or.inl (by dsimp only [tE]; rw [h0, map_zero, map_zero])
      · exact Or.inr (by unfold νR; change spec.placeC v₀ ≤ -Real.log ‖σ_0 (Fl.slope spec.markP)‖; rwa [hσ_0_norm])
    have hd : F.D (σ_E tE) = 0 ∨ spec.placeD v₀ ≤ νR (F.D (σ_E tE)) :=
      spec.hplaceD_le_val_D F v₀ (FinPlace.resPrime_comap (embK₀ToEM spec.base pf.M) v) σ_0 hσ_0_norm
    have hB1_int : ∀ {a_lo b_hi : ℝ}, 0 < a_lo → a_lo ≤ b_hi →
        MeasureTheory.IntegrableOn (fun z : ℝ => I₁ (spec.placeC v₀) (w_v * z) / z ^ 2)
          (Set.Ico a_lo b_hi) MeasureTheory.volume :=
      fun {a_lo b_hi} ha hab => by
        have hI1 : Continuous (fun z : ℝ => I₁ (spec.placeC v₀) (w_v * z)) := by
          unfold I₁
          have hlin : Continuous (fun z : ℝ => w_v * z / 2) := (continuous_const.mul continuous_id).div_const 2
          exact hlin.min (continuous_const.sub hlin)
        have hcont : ContinuousOn (fun z : ℝ => I₁ (spec.placeC v₀) (w_v * z) / z ^ 2) (Set.Icc a_lo b_hi) :=
          hI1.continuousOn.div (continuousOn_pow 2) fun z hz => pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
        exact (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    have hB2_int : ∀ {a_lo b_hi : ℝ}, 0 < a_lo → a_lo ≤ b_hi →
        MeasureTheory.IntegrableOn (fun z : ℝ => I₂ (spec.placeC v₀) (spec.placeD v₀) (w_v * z) / z ^ 2)
          (Set.Ico a_lo b_hi) MeasureTheory.volume :=
      fun {a_lo b_hi} ha hab => by
        have hI2 : Continuous (fun z : ℝ => I₂ (spec.placeC v₀) (spec.placeD v₀) (w_v * z)) := by
          unfold I₂
          have hlin : Continuous (fun z : ℝ => w_v * z) := continuous_const.mul continuous_id
          exact hlin.min (continuous_const.min (continuous_const.sub hlin))
        have hcont : ContinuousOn (fun z : ℝ => I₂ (spec.placeC v₀) (spec.placeD v₀) (w_v * z) / z ^ 2) (Set.Icc a_lo b_hi) :=
          hI2.continuousOn.div (continuousOn_pow 2) fun z hz => pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
        exact (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    have hW_eq : spec.placeW v₀ =
        (∑ x ∈ S₁, B₁ (spec.placeC v₀) w_v (B x).lo (B x).hi) +
        (∑ x ∈ S₂, B₂ (spec.placeC v₀) (spec.placeD v₀) w_v (B x).lo (B x).hi) +
        (∑ x ∈ S₃, B₁ (spec.placeC v₀) w_v (B x).lo (B x).hi) := by
      unfold TwoBandSpec.placeW B₁ B₂
      rw [intervalIntegral_eq_sum_bands S₁ B spec.bands.h12 (hB_disj.subset (Set.subset_univ _)) hU1 (hB1_int spec.bands.ha₁ spec.bands.h12),
        intervalIntegral_eq_sum_bands S₂ B spec.bands.h22 (hB_disj.subset (Set.subset_univ _)) hU2 (hB2_int spec.bands.ha₂ spec.bands.h22),
        intervalIntegral_eq_sum_bands S₃ B spec.bands.h21 (hB_disj.subset (Set.subset_univ _)) hU3 (hB1_int spec.bands.hb₂ spec.bands.h21)]
    have hle_S1 : ∑ x ∈ S₁, B₁ (spec.placeC v₀) w_v (B x).lo (B x).hi ≤
        ∑ x ∈ S₁, ∫ u in (D_k x.1).lo..(D_k x.1).hi, isoFn x.1 x.2 u / u ^ 2 := by
      refine Finset.sum_le_sum fun x hx => ?_
      have ha1 : a_m x.1 x.2 = 1 := (Finset.mem_filter.mp hx).2.1
      have hge := lem_E1layers_order1_integral_ge F σ_E (x.2.val : ℤ) hc
        (w := w_v) (D_k x.1).pos (D_k x.1).lt.le
      rw [zpow_natCast] at hge
      refine hge.trans_eq (intervalIntegral.integral_congr fun u _ => ?_)
      dsimp only [isoFn]
      rw [isolatedMarkSystem_congr_order F σ_E (x.2.val : ℤ) (ha_m_le2 x.1 x.2) (by omega) tE ha1]
    have hle_S3 : ∑ x ∈ S₃, B₁ (spec.placeC v₀) w_v (B x).lo (B x).hi ≤
        ∑ x ∈ S₃, ∫ u in (D_k x.1).lo..(D_k x.1).hi, isoFn x.1 x.2 u / u ^ 2 := by
      refine Finset.sum_le_sum fun x hx => ?_
      have ha1 : a_m x.1 x.2 = 1 := (Finset.mem_filter.mp hx).2.1
      have hge := lem_E1layers_order1_integral_ge F σ_E (x.2.val : ℤ) hc
        (w := w_v) (D_k x.1).pos (D_k x.1).lt.le
      rw [zpow_natCast] at hge
      refine hge.trans_eq (intervalIntegral.integral_congr fun u _ => ?_)
      dsimp only [isoFn]
      rw [isolatedMarkSystem_congr_order F σ_E (x.2.val : ℤ) (ha_m_le2 x.1 x.2) (by omega) tE ha1]
    have hle_S2 : ∑ x ∈ S₂, B₂ (spec.placeC v₀) (spec.placeD v₀) w_v (B x).lo (B x).hi ≤
        ∑ x ∈ S₂, ∫ u in (D_k x.1).lo..(D_k x.1).hi, isoFn x.1 x.2 u / u ^ 2 := by
      refine Finset.sum_le_sum fun x hx => ?_
      have ha2 : a_m x.1 x.2 = 2 := (Finset.mem_filter.mp hx).2
      have hge := lem_E1layers_order2_integral_ge F σ_E (x.2.val : ℤ) ht_norm hc hd
        (w := w_v) (D_k x.1).pos (D_k x.1).lt.le
      rw [zpow_natCast] at hge
      refine hge.trans_eq (intervalIntegral.integral_congr fun u _ => ?_)
      dsimp only [isoFn]
      rw [isolatedMarkSystem_congr_order F σ_E (x.2.val : ℤ) (ha_m_le2 x.1 x.2) (by omega) tE ha2]
    have hsum_univ :
        (∑ x ∈ S₁, ∫ u in (D_k x.1).lo..(D_k x.1).hi, isoFn x.1 x.2 u / u ^ 2) +
        (∑ x ∈ S₂, ∫ u in (D_k x.1).lo..(D_k x.1).hi, isoFn x.1 x.2 u / u ^ 2) +
        (∑ x ∈ S₃, ∫ u in (D_k x.1).lo..(D_k x.1).hi, isoFn x.1 x.2 u / u ^ 2) =
        ∑ m : Fin K_p, ∑ s : Fin (S_max + 1), ∫ u in (D_k m).lo..(D_k m).hi, isoFn m s u / u ^ 2 := by
      rw [← Finset.sum_union h12_disj, ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13_disj, h23_disj⟩)]
      have hprod : (∑ x : Fin K_p × Fin (S_max + 1), ∫ u in (D_k x.1).lo..(D_k x.1).hi, isoFn x.1 x.2 u / u ^ 2) =
          ∑ m : Fin K_p, ∑ s : Fin (S_max + 1), ∫ u in (D_k m).lo..(D_k m).hi, isoFn m s u / u ^ 2 :=
        Fintype.sum_prod_type _
      rw [← hprod]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have ha0 : a_m x.1 x.2 = 0 := by
        have hle2 := ha_m_le2 x.1 x.2
        by_contra hne
        have h12 : a_m x.1 x.2 = 1 ∨ a_m x.1 x.2 = 2 := by omega
        rcases h12 with h1 | h2
        · rcases h1_split x h1 with hS1 | hS3
          · exact hx (Finset.mem_union_left _ (Finset.mem_union_left _ hS1))
          · exact hx (Finset.mem_union_right _ hS3)
        · exact hx (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)))
      have hzero_fn : ∀ u : ℝ, isoFn x.1 x.2 u / u ^ 2 = 0 := fun u => by
        have hiso0 : isoFn x.1 x.2 u = 0 := by
          dsimp only [isoFn]
          rw [isolatedMarkSystem_congr_order F σ_E (x.2.val : ℤ) (ha_m_le2 x.1 x.2) (by omega) tE ha0]
          exact isolatedMarkSystem_order_zero F σ_E (x.2.val : ℤ) tE (u * w_v / 2)
        rw [hiso0, zero_div]
      simp_rw [hzero_fn, intervalIntegral.integral_zero]
    rw [hW_eq]
    linarith
  -- Step 3: Assemble via `pf.X.h_D_v_sym ⟨v, hv⟩`!
  have hmain_int : spec.placeW v₀ + pf.X.repCorr_v ⟨v, hv⟩ ≤
      ∑ m : Fin K_p, ∫ u in (D_k m).lo..(D_k m).hi,
        realWeightedPivotSum F
          (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
            (flagMatZ pf v) (flagMatZ_det pf v)
            (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m))
          ![u * w_v / 2, -(u * w_v / 2)] / u ^ 2 := by
    have hsum_sep := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K_p))) fun m _ => hsep_int m
    rw [Finset.sum_add_distrib, hrep_total] at hsum_sep
    linarith
  have hDv := pf.X.h_D_v_sym ⟨v, hv⟩
  have he_card : (Fintype.card pf.F_data.G : ℝ) = (Module.finrank ℚ (EM spec.base pf.M) : ℝ) := by
    exact_mod_cast card_F_G_eq_finrank_EM spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  have he_pos : (0 : ℝ) < (Module.finrank ℚ (EM spec.base pf.M) : ℝ) :=
    Nat.cast_pos.mpr Module.finrank_pos
  have hDv_mul : pf.X.D_v_sym ⟨v, hv⟩ =
      (Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
        ((dynkinIndex (2 * pf.m) : ℝ) * (pf.X.G_v ⟨v, hv⟩ + pf.X.repCorr_v ⟨v, hv⟩) +
          (symRank (2 * pf.m) : ℝ) * pf.X.C_p0_nt ⟨v, hv⟩ +
          (pf.X.δ_v ⟨v, hv⟩ / 2) * pf.X.qSqInt) := by
    have hDv' : pf.X.D_v_sym ⟨v, hv⟩ / (Module.finrank ℚ (EM spec.base pf.M) : ℝ) =
        (dynkinIndex (2 * pf.m) : ℝ) * (pf.X.G_v ⟨v, hv⟩ + pf.X.repCorr_v ⟨v, hv⟩) +
          (symRank (2 * pf.m) : ℝ) * pf.X.C_p0_nt ⟨v, hv⟩ +
          (pf.X.δ_v ⟨v, hv⟩ / 2) * pf.X.qSqInt := by
      rwa [← he_card]
    exact ((div_eq_iff he_pos.ne').mp hDv').trans (mul_comm _ _)
  rw [hDv_mul, pf.hX_G_v ⟨v, hv⟩, pf.hX_C_p0_nt ⟨v, hv⟩, pf.hX_δ_v ⟨v, hv⟩]
  have hdyn_nn : (0 : ℝ) ≤ (dynkinIndex (2 * pf.m) : ℝ) := Nat.cast_nonneg _
  have hmul_le :
      (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * ((dynkinIndex (2 * pf.m) : ℝ) *
        ((spec.placeW v₀ - C_p0 v.resPrime.val spec.bands.aProfile / 2) + pf.X.repCorr_v ⟨v, hv⟩)) ≤
      (Module.finrank ℚ (EM spec.base pf.M) : ℝ) * ((dynkinIndex (2 * pf.m) : ℝ) *
        ((∑ m : Fin K_p, ∫ u in (D_k m).lo..(D_k m).hi,
            realWeightedPivotSum F
              (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
                (flagMatZ pf v) (flagMatZ_det pf v)
                (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m))
              ![u * w_v / 2, -(u * w_v / 2)] / u ^ 2) - (1 / 2 : ℝ) * C_p0 v.resPrime.val spec.bands.aProfile)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hdyn_nn) he_pos.le
    linarith
  linarith

/-- **Symmetric-Block Local Volume Nonnegativity outside `pf.V_set`
(`localColength_symBlock_nonneg_outside`):**
at every finite place `v ∉ pf.V_set`, the integrated `C`-scaled symmetric leading local colength
(minus the `C`-scaling shift) is `≥ 0`! -/
theorem localColength_symBlock_nonneg_outside {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M)) (hv : v ∉ pf.V_set)
    {C : ℕ} (hC : 0 < C)
    (hclear : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (D₀ : Band) (hD₀ : Period v.resPrime D₀) (hD₀_le : D₀.hi ≤ fsp.u_min)
    {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ m : Fin K_p, (D_k m : Set ℝ)) = (D₀ : Set ℝ))
    (hgt_Smax : ∀ (m : Fin K_p) (s : ℕ), S_max < s →
      ∀ u ∈ (D_k m : Set ℝ), ∀ i : Fin fsp.N_part, (v.resPrime.val : ℝ) ^ s * u ∉ (fsp.part.piece i : Set ℝ))
    (hpieceAt : ∀ (m : Fin K_p) (s : Fin (S_max + 1)),
      match pieceAt m s with
      | some i => ∀ u ∈ (D_k m : Set ℝ), (v.resPrime.val : ℝ) ^ s.val * u ∈ (fsp.part.piece i : Set ℝ)
      | none => ∀ u ∈ (D_k m : Set ℝ), ∀ i : Fin fsp.N_part, (v.resPrime.val : ℝ) ^ s.val * u ∉ (fsp.part.piece i : Set ℝ)) :
    0 ≤
      (∑ m : Fin K_p, ∫ u in (D_k m : Set ℝ),
        localColength (symLeadReq fsp v hclear pieceAt m)
          (symLeadReq_indep fsp v hC hclear pieceAt m)
          (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
          u⁻¹ ∂logHaar) -
      (valDomainOC v.resPrime).val (C : OC v.resPrime) *
        ∑ m : Fin K_p, (D_k m).width *
          ∑ x : (Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
            ((symLeadReq fsp v hclear pieceAt m).order x : ℝ) *
              ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear pieceAt m).slot x).1)⁻¹ := by
  let F := fontaineModel v.resPrime
  let v₀ : FinPlace (spec.base.K₀) := v.comap (embK₀ToEM spec.base pf.M)
  let σ_E : EM spec.base pf.M →+* ℂ_[v.resPrime] := (algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding
  let σ_0 : spec.base.K₀ →+* ℂ_[v.resPrime] := σ_E.comp (embK₀ToEM spec.base pf.M)
  have hσ_E_norm : ∀ x : EM spec.base pf.M, ‖σ_E x‖ = v.abv x := fun x => by
    dsimp only [σ_E]
    rw [RingHom.comp_apply, ← PadicComplex.coe_eq, PadicComplex.norm_extends v.resPrime.val, FinPlace.norm_embedding]
  have hσ_0_norm : ∀ x : spec.base.K₀, ‖σ_0 x‖ = v₀.abv x := fun x => by
    dsimp only [σ_0, v₀]
    rw [RingHom.comp_apply, hσ_E_norm, FinPlace.abv_comap]
  have hp_not_SP : v.resPrime ∉ pf.S_P := fun hp => by
    apply hv
    rw [pf.hV_set, Finset.mem_biUnion]
    exact ⟨v.resPrime, hp, mem_pPlaces.mpr rfl⟩
  have hv₀_p : v₀.resPrime = v.resPrime := FinPlace.resPrime_comap (embK₀ToEM spec.base pf.M) v
  have hv₀_not_bad : v₀.resPrime ∉ spec.badPrimes := fun h => hp_not_SP (hv₀_p ▸ pf.hbad_sub h)
  have hlog_max0 : Real.log (max (v₀.abv (spec.markP 0)) (v₀.abv (spec.markP 1))) = 0 := by
    by_contra hne
    exact hp_not_SP (hv₀_p ▸ pf.hmark_mem v₀ hne)
  have hD_zero : spec.placeD v₀ = 0 := spec.hplaceD_outside v₀ hv₀_not_bad
  have hfw0 : ∀ (u : ℝ) (k_idx : Fin (2 * pf.m + 1)),
      u * (frameSymBlock fsp).flagWeights v k_idx =
        ((pf.m : ℝ) - (k_idx.val : ℝ)) * 0 := fun u k_idx => by
    dsimp only [frameSymBlock, AdmissibleBlock.flagWeights, frameSymData]
    rw [ite_eq_right hv]
    change u * (0 : ℝ) = ((pf.m : ℝ) - (k_idx.val : ℝ)) * 0
    ring
  have hflag1 : flagMatZ pf v = 1 := by unfold flagMatZ; rw [ite_eq_right hv]
  let M_v : Matrix (Fin 2) (Fin 2) (EM spec.base pf.M) :=
    markMatEM spec pf.M * ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)))⁻¹
  have hM_eq : M_v = markMatEM spec pf.M := by
    dsimp only [M_v]
    rw [hflag1, Matrix.map_one (Int.castRingHom (EM spec.base pf.M)) (map_zero _) (map_one _),
      Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix (Fin 2) (Fin 2) (EM spec.base pf.M))),
      Matrix.mul_one]
  have hM_det : M_v.det = 1 := hM_eq ▸ markMatEM_det spec pf.M
  have hMv_row0 : M_v 0 0 = embK₀ToEM spec.base pf.M (spec.markP 0) ∧
      M_v 0 1 = embK₀ToEM spec.base pf.M (spec.markP 1) := by
    rw [hM_eq]; exact ⟨markMatEM_row0 spec pf.M 0, markMatEM_row0 spec pf.M 1⟩
  have hmax_log0 : Real.log (max ‖σ_E (M_v 0 0)‖ ‖σ_E (M_v 0 1)‖) = 0 := by
    rw [hMv_row0.1, hMv_row0.2, hσ_E_norm, hσ_E_norm, ← FinPlace.abv_comap, ← FinPlace.abv_comap]
    exact hlog_max0
  -- Identify the ratio in `rank2Sys_separate_isolatedMark` with `± embK₀ToEM ((spec.placeFlag v₀).slope spec.markP)`!
  have hd_slope := spec.hplaceD_le_val_D F v₀ hv₀_p σ_0 hσ_0_norm
  rw [hD_zero] at hd_slope
  let a_m (m : Fin K_p) : Fin (S_max + 1) → ℕ := fun s => (pieceAt m s).elim 0 fsp.aNat
  let t_m (m : Fin K_p) : Fin (S_max + 1) → ℕ := fun s => (pieceAt m s).elim 0 fsp.tNat
  have ha_m_le2 : ∀ m s, a_m m s ≤ 2 := fun m s => by
    dsimp only [a_m]; cases pieceAt m s with
    | none => simp
    | some i => exact fsp.haNat_le_2 i
  have hiso_nonneg : ∀ (m : Fin K_p) (s : Fin (S_max + 1)),
      0 ≤ if ‖σ_E (M_v 0 1)‖ ≤ ‖σ_E (M_v 0 0)‖ then
            realWeightedPivotSum F (isolatedMarkSystem F σ_E (s.val : ℤ) (a_m m s) (ha_m_le2 m s) (M_v 0 1 / M_v 0 0)) ![0, 0]
          else
            realWeightedPivotSum F (isolatedMarkSystem F σ_E (s.val : ℤ) (a_m m s) (ha_m_le2 m s) (M_v 0 0 / M_v 0 1)) ![0, 0] := by
    intro m s
    have hnorm_iff : ‖σ_E (M_v 0 1)‖ ≤ ‖σ_E (M_v 0 0)‖ ↔ v₀.abv (spec.markP 1) ≤ v₀.abv (spec.markP 0) := by
      rw [hMv_row0.1, hMv_row0.2, hσ_E_norm, hσ_E_norm, ← FinPlace.abv_comap, ← FinPlace.abv_comap]
    have haux : ∀ (t : EM spec.base pf.M), ‖σ_E t‖ ≤ 1 →
        (F.D (σ_E t) = 0 ∨ 0 ≤ νR (F.D (σ_E t))) →
        0 ≤ realWeightedPivotSum F (isolatedMarkSystem F σ_E (s.val : ℤ) (a_m m s) (ha_m_le2 m s) t) ![0, 0] := by
      intro t ht_norm ht_D
      have h00 : (![0, 0] : Fin 2 → ℝ) = ![(0 : ℝ) * 0 / 2, -((0 : ℝ) * 0 / 2)] := by
        ext j; fin_cases j <;> simp
      rw [h00]
      have hc0 : σ_E t = 0 ∨ 0 ≤ νR (σ_E t) := by
        by_cases ht0 : σ_E t = 0
        · exact Or.inl ht0
        · refine Or.inr ?_
          unfold νR
          have hpos : 0 < ‖σ_E t‖ := norm_pos_iff.mpr ht0
          linarith [Real.log_nonpos hpos.le ht_norm]
      have ha_cases : a_m m s = 0 ∨ a_m m s = 1 ∨ a_m m s = 2 := by have := ha_m_le2 m s; omega
      rcases ha_cases with h0 | h1 | h2
      · rw [isolatedMarkSystem_congr_order F σ_E (s.val : ℤ) (ha_m_le2 m s) (by omega) t h0,
          isolatedMarkSystem_order_zero]
      · rw [isolatedMarkSystem_congr_order F σ_E (s.val : ℤ) (ha_m_le2 m s) (by omega) t h1]
        have hge := lem_E1layers_order1_ge F σ_E (s.val : ℤ) hc0 0 0
        have hI10 : I₁ 0 ((v.resPrime.val : ℝ) ^ (s.val : ℤ) * 0 * 0) = 0 := by simp [I₁]
        rw [hI10, mul_zero] at hge
        exact hge
      · rw [isolatedMarkSystem_congr_order F σ_E (s.val : ℤ) (ha_m_le2 m s) (by omega) t h2]
        have hge := lem_E1layers_order2_ge F σ_E (s.val : ℤ) ht_norm hc0 ht_D 0 0
        have hI20 : I₂ 0 0 ((v.resPrime.val : ℝ) ^ (s.val : ℤ) * 0 * 0) = 0 := by simp [I₂]
        rw [hI20, mul_zero] at hge
        exact hge
    by_cases hle : ‖σ_E (M_v 0 1)‖ ≤ ‖σ_E (M_v 0 0)‖
    · rw [ite_eq_left hle]
      have hle0 : v₀.abv (spec.markP 1) ≤ v₀.abv (spec.markP 0) := hnorm_iff.mp hle
      have hFl : spec.placeFlag v₀ = coordFlag0 := by
        rw [spec.hplaceFlag_outside v₀ hv₀_not_bad, ite_eq_left hle0]
      have hslope_eq : (spec.placeFlag v₀).slope (spec.markP) = spec.markP 1 / spec.markP 0 := by
        rw [hFl]; simp [UnimodFlag.slope, UnimodFlag.cross, UnimodFlag.pivot, coordFlag0]
      have ht_eq : M_v 0 1 / M_v 0 0 = embK₀ToEM spec.base pf.M ((spec.placeFlag v₀).slope (spec.markP)) := by
        rw [hMv_row0.1, hMv_row0.2, hslope_eq, map_div₀]
      have h0_ne : σ_E (M_v 0 0) ≠ 0 := by
        intro h0
        have h1_0 : σ_E (M_v 0 1) = 0 := norm_le_zero_iff.mp (by rwa [h0, norm_zero] at hle)
        have hm0 : M_v 0 0 = 0 := σ_E.injective (h0.trans (map_zero σ_E).symm)
        have hm1 : M_v 0 1 = 0 := σ_E.injective (h1_0.trans (map_zero σ_E).symm)
        have : M_v.det = 0 := by simp [Matrix.det_fin_two, hm0, hm1]
        rw [hM_det] at this; exact one_ne_zero this
      refine haux (M_v 0 1 / M_v 0 0) ?_ ?_
      · rw [map_div₀, norm_div]
        exact (div_le_one (norm_pos_iff.mpr h0_ne)).mpr hle
      · rw [ht_eq]; exact hd_slope
    · rw [ite_eq_right hle]
      have hle0 : ¬ (v₀.abv (spec.markP 1) ≤ v₀.abv (spec.markP 0)) := mt hnorm_iff.mpr hle
      have hFl : spec.placeFlag v₀ = coordFlag1 := by
        rw [spec.hplaceFlag_outside v₀ hv₀_not_bad, ite_eq_right hle0]
      have hslope_eq : (spec.placeFlag v₀).slope (spec.markP) = -(spec.markP 0 / spec.markP 1) := by
        rw [hFl]; simp [UnimodFlag.slope, UnimodFlag.cross, UnimodFlag.pivot, coordFlag1, neg_div]
      have ht_eq : M_v 0 0 / M_v 0 1 = -embK₀ToEM spec.base pf.M ((spec.placeFlag v₀).slope (spec.markP)) := by
        rw [hMv_row0.1, hMv_row0.2, hslope_eq, map_neg, neg_neg, map_div₀]
      have h1_ne : σ_E (M_v 0 1) ≠ 0 := by
        intro h1; rw [h1, norm_zero] at hle; exact hle (norm_nonneg _)
      have hnorm_t : ‖σ_E (M_v 0 0 / M_v 0 1)‖ ≤ 1 := by
        rw [map_div₀, norm_div]
        exact (div_le_one (norm_pos_iff.mpr h1_ne)).mpr (le_of_not_ge hle)
      refine haux (M_v 0 0 / M_v 0 1) hnorm_t ?_
      rw [ht_eq, map_neg]
      let x₀ : ℂ_[v.resPrime] := σ_0 ((spec.placeFlag v₀).slope (spec.markP))
      have hx₀_le : ‖x₀‖ ≤ 1 := by
        have h1 : ‖-x₀‖ ≤ 1 := by simpa [x₀, σ_0, ht_eq] using hnorm_t
        rwa [norm_neg] at h1
      have hDx₀_le : ‖F.D x₀‖ ≤ 1 := by
        rcases hd_slope with h0 | hleD
        · rw [show F.D x₀ = 0 from h0, norm_zero]; norm_num
        · by_contra hgt
          have hlog := Real.log_pos (lt_of_not_ge hgt)
          have : 0 ≤ -Real.log ‖F.D x₀‖ := hleD
          linarith
      have hDneg_le : ‖F.D (-x₀)‖ ≤ 1 := by
        have h1 := TwoBand.Height.norm_D_neg_add_le F x₀
        have h2 : F.D (-x₀) = (F.D (-x₀) + F.D x₀) + -(F.D x₀) := by ring
        rw [h2]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans hx₀_le) (by rwa [norm_neg]))
      change F.D (-x₀) = 0 ∨ 0 ≤ νR (F.D (-x₀))
      by_cases h0 : F.D (-x₀) = 0
      · exact Or.inl h0
      · refine Or.inr ?_
        unfold νR
        linarith [Real.log_nonpos (norm_pos_iff.mpr h0).le hDneg_le]
  -- Now evaluate each piece `m` with `localColength_symLeadReq_formula` at `w_u = 0`!
  have hsplit : (∑ m : Fin K_p, ∫ u in (D_k m : Set ℝ),
      localColength (symLeadReq fsp v hclear pieceAt m)
        (symLeadReq_indep fsp v hC hclear pieceAt m)
        (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
        u⁻¹ ∂logHaar) -
      (valDomainOC v.resPrime).val (C : OC v.resPrime) *
        ∑ m : Fin K_p, (D_k m).width *
          ∑ x : (Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
            ((symLeadReq fsp v hclear pieceAt m).order x : ℝ) *
              ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear pieceAt m).slot x).1)⁻¹ =
      ∑ m : Fin K_p, (D_k m).width *
        ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
          ((dynkinIndex (2 * pf.m) : ℝ) *
            (realWeightedPivotSum F
              (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
                (flagMatZ pf v) (flagMatZ_det pf v)
                (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m)) ![0, 0] -
              (1 / 2 : ℝ) * slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (a_m m)) +
            (symRank (2 * pf.m) : ℝ) *
              slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (fun s => 2 * pf.m * t_m m s)) +
        ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * differentVal v.resPrime (EM spec.base pf.M) / 2) *
          ∑ sk : Fin (S_max + 1) × Fin (2 * pf.m + 1),
            ((pf.m * (2 * t_m m sk.1 - a_m m sk.1) + (2 * pf.m - sk.2.val) * a_m m sk.1 : ℕ) : ℝ) ^ 2 *
              ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hconst : ∀ u : ℝ,
        localColength (symLeadReq fsp v hclear pieceAt m)
          (symLeadReq_indep fsp v hC hclear pieceAt m)
          (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) =
        localColength (symLeadReq fsp v hclear pieceAt m)
          (symLeadReq_indep fsp v hC hclear pieceAt m)
          (fun k_idx => ((pf.m : ℝ) - (k_idx.val : ℝ)) * 0) := fun u => by
      congr 1; exact funext (hfw0 u)
    have hfun : (fun u : ℝ =>
        localColength (symLeadReq fsp v hclear pieceAt m)
          (symLeadReq_indep fsp v hC hclear pieceAt m)
          (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) * u⁻¹) =
        fun u =>
          localColength (symLeadReq fsp v hclear pieceAt m)
            (symLeadReq_indep fsp v hC hclear pieceAt m)
            (fun k_idx => ((pf.m : ℝ) - (k_idx.val : ℝ)) * 0) * u⁻¹ := by
      ext u; rw [hconst u]
    rw [hfun, MeasureTheory.integral_const_mul, (D_k m).integral_inv]
    have hfm := localColength_symLeadReq_formula fsp v hC hclear pieceAt m 0
    have h00 : (![(0 : ℝ) / 2, -((0 : ℝ) / 2)] : Fin 2 → ℝ) = ![0, 0] := by ext j; fin_cases j <;> simp
    rw [h00] at hfm
    linear_combination (D_k m).width * hfm
  rw [hsplit]
  have hCa0 : ∑ m : Fin K_p, (D_k m).width *
      slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (a_m m) = 0 := by
    rw [slotPairContactA_period_folded v.resPrime fsp.part fsp.hu_min fsp.hbounds D₀ hD₀ hD₀_le D_k pieceAt
      hD_disj hD_union hgt_Smax
      (fun m s => by have h := hpieceAt m s; cases hEq : pieceAt m s <;> (rw [hEq] at h; exact h))
      spec.bands.aProfile fsp.aNat fsp.ha_on fsp.ha_out]
    have hratio_le : spec.bands.b₁ / spec.bands.a₁ ≤ (v.resPrime.val : ℝ) := by
      by_contra hlt
      exact hp_not_SP (pf.ha_mem v.resPrime (not_le.mp hlt))
    exact spec.bands.C_p0_aProfile_eq_zero_of_ratio_le hratio_le
  have hslot_nn : ∀ (m : Fin K_p) (f : Fin (S_max + 1) → ℕ),
      0 ≤ slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) f := fun m f => by
    rw [slotPairContactA_eq_AZ]
    unfold slotPairContactAZ
    refine Finset.sum_nonneg fun s₁ _ => Finset.sum_nonneg fun s₂ _ => ?_
    have hc_nn : 0 ≤ contactR v.resPrime (s₂.val : ℤ) (s₁.val : ℤ) := by
      unfold contactR
      have hp1 : (1 : ℝ) ≤ (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt.le
      have hlog : 0 ≤ Real.log (v.resPrime.val : ℝ) := Real.log_nonneg hp1
      have hpow : (0 : ℝ) ≤ (v.resPrime.val : ℝ) ^ (-(max (s₂.val : ℤ) (s₁.val : ℤ))) :=
        zpow_nonneg (by linarith) _
      exact mul_nonneg hpow hlog
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hc_nn
  have hdiff_nn : 0 ≤ differentVal v.resPrime (EM spec.base pf.M) := by
    unfold differentVal
    have hne : (NumberField.discr (EM spec.base pf.M) : ℂ_[v.resPrime]) ≠ 0 := discr_cast_padic_ne_zero v.resPrime (EM spec.base pf.M)
    have hle1 : ‖(NumberField.discr (EM spec.base pf.M) : ℂ_[v.resPrime])‖ ≤ 1 :=
      TwoBand.Height.norm_intCast_le_one F (NumberField.discr (EM spec.base pf.M))
    have hlog : Real.log ‖(NumberField.discr (EM spec.base pf.M) : ℂ_[v.resPrime])‖ ≤ 0 :=
      Real.log_nonpos (norm_pos_iff.mpr hne).le hle1
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hr2_nn : ∀ m : Fin K_p,
      0 ≤ realWeightedPivotSum F
        (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
          (flagMatZ pf v) (flagMatZ_det pf v)
          (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m)) ![0, 0] := fun m => by
    have hsep := (rank2Sys_separate_isolatedMark F σ_E (fun s : Fin (S_max + 1) => (s.val : ℤ))
      (fun _ _ h => Fin.ext (Int.ofNat.inj h))
      (fun _ => M_v) (fun _ => hM_det)
      (a_m m) (fun s => max 1 (a_m m s)) (fun _ => le_max_left 1 _) (fun _ => le_max_right 1 _)
      (ha_m_le2 m) 0).1
    have hneg0 : (-0 : ℝ) = 0 := neg_zero
    simp only [hneg0, hmax_log0, mul_zero, Finset.sum_const_zero, add_zero, sub_nonneg] at hsep
    exact (Finset.sum_nonneg fun s _ => hiso_nonneg m s).trans hsep
  -- Now expand the sum and use `hCa0`, `hr2_nn`, `hslot_nn`, `hdiff_nn`!
  have hexpand :
      (∑ m : Fin K_p, (D_k m).width *
        ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
          ((dynkinIndex (2 * pf.m) : ℝ) *
            (realWeightedPivotSum F
              (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
                (flagMatZ pf v) (flagMatZ_det pf v)
                (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m)) ![0, 0] -
              (1 / 2 : ℝ) * slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (a_m m)) +
            (symRank (2 * pf.m) : ℝ) *
              slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (fun s => 2 * pf.m * t_m m s)) +
        ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * differentVal v.resPrime (EM spec.base pf.M) / 2) *
          ∑ sk : Fin (S_max + 1) × Fin (2 * pf.m + 1),
            ((pf.m * (2 * t_m m sk.1 - a_m m sk.1) + (2 * pf.m - sk.2.val) * a_m m sk.1 : ℕ) : ℝ) ^ 2 *
              ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹)) =
      (∑ m : Fin K_p, (D_k m).width *
        ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) *
          ((dynkinIndex (2 * pf.m) : ℝ) *
            realWeightedPivotSum F
              (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
                (flagMatZ pf v) (flagMatZ_det pf v)
                (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m)) ![0, 0] +
            (symRank (2 * pf.m) : ℝ) *
              slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (fun s => 2 * pf.m * t_m m s)) +
        ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * differentVal v.resPrime (EM spec.base pf.M) / 2) *
          ∑ sk : Fin (S_max + 1) × Fin (2 * pf.m + 1),
            ((pf.m * (2 * t_m m sk.1 - a_m m sk.1) + (2 * pf.m - sk.2.val) * a_m m sk.1 : ℕ) : ℝ) ^ 2 *
              ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹)) -
      ((Module.finrank ℚ (EM spec.base pf.M) : ℝ) * (dynkinIndex (2 * pf.m) : ℝ) * (1 / 2 : ℝ)) *
        (∑ m : Fin K_p, (D_k m).width * slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (a_m m)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hexpand, hCa0, mul_zero, sub_zero]
  refine Finset.sum_nonneg fun m _ => ?_
  have hw_nn : 0 ≤ (D_k m).width := (D_k m).width_pos.le
  have hsq_nn : 0 ≤ ∑ sk : Fin (S_max + 1) × Fin (2 * pf.m + 1),
      ((pf.m * (2 * t_m m sk.1 - a_m m sk.1) + (2 * pf.m - sk.2.val) * a_m m sk.1 : ℕ) : ℝ) ^ 2 *
        ((v.resPrime.val : ℝ) ^ sk.1.val)⁻¹ :=
    Finset.sum_nonneg fun sk _ => by positivity
  have hterm1 : 0 ≤ realWeightedPivotSum F
      (rank2MarkSys F σ_E (fun s : Fin (S_max + 1) => s.val) Fin.val_injective
        (flagMatZ pf v) (flagMatZ_det pf v)
        (fun _ => markMatEM spec pf.M) (fun _ => markMatEM_det spec pf.M) (a_m m)) ![0, 0] := hr2_nn m
  have hterm2 : 0 ≤ slotPairContactA v.resPrime (fun s : Fin (S_max + 1) => s.val) (fun s => 2 * pf.m * t_m m s) :=
    hslot_nn m _
  positivity

/-- Polymorphic kernel-fast helper for `localColength_scBlock_eq_C_local`: computes `localColength`
of a `C`-scaled rank-1 scalar request with `row = 1` over an abstract Galois number field `K`. -/
private lemma localColength_scalar_scaleNat_eq
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (v : FinPlace K) {α : Type*} [Fintype α] [LinearOrder α]
    (req : LocalReq v.resPrime K α 1) (hInd0 : req.Indep) (hrow : ∀ a, req.row a 0 = 1)
    {C : ℕ} (hC : 0 < C) (hIndC : (req.scaleNat C).Indep) :
    localColength (req.scaleNat C) hIndC (fun _ => (0 : ℝ)) =
      pairContactSum (p := v.resPrime) (K := K) req.slot (fun a => (req.order a : ℝ)) +
      (valDomainOC v.resPrime).val (C : OC v.resPrime) *
        ∑ x : α, (req.order x : ℝ) * ((v.resPrime.val : ℝ) ^ (req.slot x).1)⁻¹ := by
  rw [localColength_scaleNat (v := v) req hInd0 hC.ne' hIndC]
  congr 1
  have h0_eq : (fun _ : Fin 1 => (0 : ℝ)) = fun _ => (valDomainV0 v.resPrime).val (1 : V0 v.resPrime) := by
    ext _; exact (valDomainV0 v.resPrime).val_one.symm
  rw [h0_eq, localColength_val req hInd0 (fun _ => 1) (fun _ => one_ne_zero)]
  exact localColengthVal_scalar_eq_pairContactSum req hInd0 hrow

/-- **Scalar-Block Local Volume Identity (`localColength_scBlock_eq_C_local`):**
at every finite place `v` and every scalar block `h : pf.pres.ιH`, the integrated `C`-scaled
rank-1 scalar leading local colength (minus the `C`-scaling shift) equals
`(C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v) (pf.pres.q_sc h) (pf.pres.q_sc h)).re`. -/
theorem localColength_scBlock_eq_C_local {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M)) (h : pf.pres.ιH)
    {C : ℕ} (hC : 0 < C)
    (D₀ : Band) (hD₀ : Period v.resPrime D₀) (hD₀_le : D₀.hi ≤ fsp.u_min)
    {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ m : Fin K_p, (D_k m : Set ℝ)) = (D₀ : Set ℝ))
    (hgt_Smax : ∀ (m : Fin K_p) (s : ℕ), S_max < s →
      ∀ u ∈ (D_k m : Set ℝ), ∀ i : Fin fsp.N_part, (v.resPrime.val : ℝ) ^ s * u ∉ (fsp.part.piece i : Set ℝ))
    (hpieceAt : ∀ (m : Fin K_p) (s : Fin (S_max + 1)),
      match pieceAt m s with
      | some i => ∀ u ∈ (D_k m : Set ℝ), (v.resPrime.val : ℝ) ^ s.val * u ∈ (fsp.part.piece i : Set ℝ)
      | none => ∀ u ∈ (D_k m : Set ℝ), ∀ i : Fin fsp.N_part, (v.resPrime.val : ℝ) ^ s.val * u ∉ (fsp.part.piece i : Set ℝ))
    (hIndC : ∀ m : Fin K_p,
      ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).scaleNat C).Indep) :
    (∑ m : Fin K_p, ∫ u in (D_k m : Set ℝ),
      localColength ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).scaleNat C)
        (hIndC m) (fun _ => (0 : ℝ)) * u⁻¹ ∂logHaar) -
      (valDomainOC v.resPrime).val (C : OC v.resPrime) *
        ∑ m : Fin K_p, (D_k m).width *
          ∑ x : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ),
            ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).order x : ℝ) *
              ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).slot x).1)⁻¹ =
      (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
        (fun g u => (pf.pres.q_sc h g u : ℂ)) (fun g u => (pf.pres.q_sc h g u : ℂ))).re := by
  let _ : LinearOrder (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hpiece : ∀ m : Fin K_p,
      localColength ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).scaleNat C)
          (hIndC m) (fun _ => (0 : ℝ)) =
        pairContactSum (p := v.resPrime) (K := EM spec.base pf.M)
          (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).slot
          (fun a => ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).order a : ℝ)) +
        (valDomainOC v.resPrime).val (C : OC v.resPrime) *
          ∑ x : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ),
            ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).order x : ℝ) *
              ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).slot x).1)⁻¹ :=
    fun m => localColength_scalar_scaleNat_eq v
      (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m)
      (reqOfProfile_indep (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m)
      (fun _ => rfl) hC (hIndC m)
  have hsum_eq :
      (∑ m : Fin K_p, ∫ u in (D_k m : Set ℝ),
        localColength ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).scaleNat C)
          (hIndC m) (fun _ => (0 : ℝ)) * u⁻¹ ∂logHaar) -
      (valDomainOC v.resPrime).val (C : OC v.resPrime) *
        ∑ m : Fin K_p, (D_k m).width *
          ∑ x : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ),
            ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).order x : ℝ) *
              ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).slot x).1)⁻¹ =
      ∑ m : Fin K_p, (D_k m).width *
        pairContactSum (p := v.resPrime) (K := EM spec.base pf.M)
          (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).slot
          (fun a => ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).order a : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MeasureTheory.integral_const_mul, (D_k m).integral_inv, hpiece m]
    ring
  rw [hsum_eq]
  exact sum_width_pairContactSum_eq_C_local pf v fsp.part fsp.hu_min fsp.hbounds
    D₀ hD₀ hD₀_le D_k pieceAt hD_disj hD_union hgt_Smax
    (fun m s => by have h := hpieceAt m s; cases hEq : pieceAt m s <;> (rw [hEq] at h; exact h))
    (pf.pres.q_sc h) (fun i g => fsp.qScNat i g h)
    (fun i g u hu => fsp.hqSc_on i g h u hu) (fun g u hu => fsp.hqSc_out g h u hu)

/-- **Global Volume Bridge (`volume_le_sum_localColength`):**
for any finite prime set `S` containing `pf.S_P` and all primes `p ≤ fsp.u_max / fsp.u_min`,
summing the local symmetric and scalar colengths (minus their `C`-scaling shifts) weighted by
`v.place.weight` over `V_all = S.biUnion (fun p => pPlaces (EM spec.base pf.M) p.val)` is at least
`pf.X.volume`! -/
theorem volume_le_sum_localColength {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (hqSq : (Fintype.card pf.F_data.G : ℝ) * pf.X.qSqInt =
      ∑ k_idx : Fin (2 * pf.m + 1),
        R2_slot pf.F_data (symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx))
    {C : ℕ} (hC : 0 < C)
    (hclear : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (S : Finset Nat.Primes) (hSP_sub : pf.S_P ⊆ S)
    (hS_ratio : ∀ p : Nat.Primes, (p.val : ℝ) ≤ fsp.u_max / fsp.u_min → p ∈ S)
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
    (hfold_width : ∀ v (f : Fin fsp.N_part → ℝ),
      ∑ m : Fin (K_p v), (D_k v m).width *
          ∑ s : Fin (S_max v + 1), ((v.resPrime.val : ℝ) ^ s.val)⁻¹ * (pieceAt v m s).elim 0 f =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).width * f i)
    (hIndSc : ∀ v (h : pf.pres.ιH) (m : Fin (K_p v)),
      ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).scaleNat C).Indep) :
    let V_all : Finset (FinPlace (EM spec.base pf.M)) := S.biUnion (fun p => pPlaces (EM spec.base pf.M) p.val)
    pf.X.volume ≤
      ∑ v ∈ V_all, v.place.weight *
        (((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
            localColength (symLeadReq fsp v hclear (pieceAt v) m)
              (symLeadReq_indep fsp v hC hclear (pieceAt v) m)
              (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
              u⁻¹ ∂logHaar) -
          (valDomainOC v.resPrime).val (C : OC v.resPrime) *
            ∑ m : Fin (K_p v), (D_k v m).width *
              ∑ x : (Fin (S_max v + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
                ((symLeadReq fsp v hclear (pieceAt v) m).order x : ℝ) *
                  ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear (pieceAt v) m).slot x).1)⁻¹) +
         ∑ h : pf.pres.ιH,
          ((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
              localColength ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).scaleNat C)
                (hIndSc v h m) (fun _ => (0 : ℝ)) * u⁻¹ ∂logHaar) -
            (valDomainOC v.resPrime).val (C : OC v.resPrime) *
              ∑ m : Fin (K_p v), (D_k v m).width *
                ∑ x : Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
                  ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).order x : ℝ) *
                    ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).slot x).1)⁻¹)) := by
  intro V_all
  unfold SymTransferInputs.volume
  simp_rw [mul_add, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · -- Symmetric block sum: `pf.V_set ⊆ V_all`, bound by `D_v_sym` on `pf.V_set` and `≥ 0` outside!
    have hV_sub : pf.V_set ⊆ V_all := by
      rw [pf.hV_set]
      exact Finset.biUnion_subset_biUnion_of_subset_left _ hSP_sub
    have h1 : ∑ v : ↥pf.V_set, pf.X.n_v v * pf.X.D_v_sym v =
        ∑ v ∈ pf.V_set.attach, v.1.place.weight * pf.X.D_v_sym v := by
      refine Finset.sum_coe_sort_eq_attach pf.V_set (fun v => pf.X.n_v v * pf.X.D_v_sym v) |>.trans ?_
      refine Finset.sum_congr rfl fun v _ => by rw [pf.hX_n_v v]
    have h2 : ∑ v ∈ pf.V_set.attach, v.1.place.weight * pf.X.D_v_sym v ≤
        ∑ v ∈ pf.V_set, v.place.weight *
          ((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
              localColength (symLeadReq fsp v hclear (pieceAt v) m)
                (symLeadReq_indep fsp v hC hclear (pieceAt v) m)
                (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
                u⁻¹ ∂logHaar) -
            (valDomainOC v.resPrime).val (C : OC v.resPrime) *
              ∑ m : Fin (K_p v), (D_k v m).width *
                ∑ x : (Fin (S_max v + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
                  ((symLeadReq fsp v hclear (pieceAt v) m).order x : ℝ) *
                    ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear (pieceAt v) m).slot x).1)⁻¹) := by
      rw [← Finset.sum_attach pf.V_set]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (localColength_symBlock_ge_D_v_sym fsp v.1 v.2 hqSq hC hclear
          (D₀ v.1) (hD₀ v.1) (hD₀_le v.1) (D_k v.1) (pieceAt v.1)
          (hD_disj v.1) (hD_union v.1) (hgt_Smax v.1) (hpieceAt v.1) (hfold_width v.1))
        v.1.place.weight_pos.le
    have h3 :
        ∑ v ∈ pf.V_set, v.place.weight *
          ((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
              localColength (symLeadReq fsp v hclear (pieceAt v) m)
                (symLeadReq_indep fsp v hC hclear (pieceAt v) m)
                (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
                u⁻¹ ∂logHaar) -
            (valDomainOC v.resPrime).val (C : OC v.resPrime) *
              ∑ m : Fin (K_p v), (D_k v m).width *
                ∑ x : (Fin (S_max v + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
                  ((symLeadReq fsp v hclear (pieceAt v) m).order x : ℝ) *
                    ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear (pieceAt v) m).slot x).1)⁻¹) ≤
        ∑ v ∈ V_all, v.place.weight *
          ((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
              localColength (symLeadReq fsp v hclear (pieceAt v) m)
                (symLeadReq_indep fsp v hC hclear (pieceAt v) m)
                (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) *
                u⁻¹ ∂logHaar) -
            (valDomainOC v.resPrime).val (C : OC v.resPrime) *
              ∑ m : Fin (K_p v), (D_k v m).width *
                ∑ x : (Fin (S_max v + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
                  ((symLeadReq fsp v hclear (pieceAt v) m).order x : ℝ) *
                    ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclear (pieceAt v) m).slot x).1)⁻¹) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hV_sub fun v _ hv_not => ?_
      exact mul_nonneg v.place.weight_pos.le
        (localColength_symBlock_nonneg_outside fsp v hv_not hC hclear
          (D₀ v) (hD₀ v) (hD₀_le v) (D_k v) (pieceAt v)
          (hD_disj v) (hD_union v) (hgt_Smax v) (hpieceAt v))
    linarith
  · -- Scalar block sum: exact equality with `∑ h, pf.X.C_sc h`!
    refine le_of_eq ?_
    rw [Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [pf.hX_C_sc h]
    have hsc_each : ∀ v ∈ V_all,
        v.place.weight *
          ((∑ m : Fin (K_p v), ∫ u in (D_k v m : Set ℝ),
              localColength ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).scaleNat C)
                (hIndSc v h m) (fun _ => (0 : ℝ)) * u⁻¹ ∂logHaar) -
            (valDomainOC v.resPrime).val (C : OC v.resPrime) *
              ∑ m : Fin (K_p v), (D_k v m).width *
                ∑ x : Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ),
                  ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).order x : ℝ) *
                    ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qScNat i g h) m).slot x).1)⁻¹) =
        v.place.weight *
          (C_local_inner pf.F_data v.resPrime.val (placeIdxOf pf v)
            (fun g u => (pf.pres.q_sc h g u : ℂ)) (fun g u => (pf.pres.q_sc h g u : ℂ))).re := fun v _ => by
      rw [localColength_scBlock_eq_C_local fsp v h hC (D₀ v) (hD₀ v) (hD₀_le v)
        (D_k v) (pieceAt v) (hD_disj v) (hD_union v) (hgt_Smax v) (hpieceAt v) (hIndSc v h)]
    rw [Finset.sum_congr rfl hsc_each]
    -- Apply `sum_placeWeight_pairContactSum_eq_C_slot`!
    let instLO : ∀ v, LinearOrder (Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ)) := fun v =>
      LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    have hglob := sum_placeWeight_pairContactSum_eq_C_slot pf fsp.part fsp.hu_min fsp.hbounds
      (pf.pres.q_sc h) (fun i g => fsp.qScNat i g h)
      (fun i g u hu => fsp.hqSc_on i g h u hu) (fun g u hu => fsp.hqSc_out g h u hu)
      S hSP_sub hS_ratio D₀ (fun v _ => hD₀ v) (fun v _ => hD₀_le v) K_p S_max D_k pieceAt
      (fun v _ => hD_disj v) (fun v _ => hD_union v) (fun v _ => hgt_Smax v)
      (fun v _ m s => by have h' := hpieceAt v m s; cases hEq : pieceAt v m s <;> (rw [hEq] at h'; exact h'))
      instLO
    rw [← hglob]
    refine Finset.sum_congr rfl fun v _ => ?_
    let _ := instLO v
    rw [sum_width_pairContactSum_eq_C_local pf v fsp.part fsp.hu_min fsp.hbounds
      (D₀ v) (hD₀ v) (hD₀_le v) (D_k v) (pieceAt v)
      (hD_disj v) (hD_union v) (hgt_Smax v)
      (fun m s => by have h' := hpieceAt v m s; cases hEq : pieceAt v m s <;> (rw [hEq] at h'; exact h'))
      (pf.pres.q_sc h) (fun i g => fsp.qScNat i g h)
      (fun i g u hu => fsp.hqSc_on i g h u hu) (fun g u hu => fsp.hqSc_out g h u hu)]

end Section3

/-! ## Section 4 · Integral Graph Triangularization (`htri`, Portal `M_chg`), Global Product Formula & Ordered Log-Volumes -/

section Section4

open scoped ComplexOrder

variable {spec : TwoBandSpec}

/-! ### 4.1 Coordinate Equivalences, Flat Block-Diagonal Flag Matrix, and Integral Packet Matrix `L_pkt` -/

/-- Number of blocks `B = 1 + |ιH|` in `frameBlocks fsp`. -/
abbrev frameNumBlocks (pf : PresentedFrame spec) : ℕ :=
  1 + Fintype.card pf.pres.ιH

/-- Total rank `r_tot = (2 * m + 1) + |ιH|` of `frameBlocks fsp`. -/
abbrev frameTotalRank (pf : PresentedFrame spec) : ℕ :=
  (2 * pf.m + 1) + Fintype.card pf.pres.ιH

lemma frameBlocks_rank_sym {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) :
    (frameBlocks fsp (pf.mfr.blockEquiv.symm none)).rank = 2 * pf.m + 1 := by
  rw [frameBlocks_sym]; rfl

lemma frameBlocks_rank_sc {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) (h : pf.pres.ιH) :
    (frameBlocks fsp (pf.mfr.blockEquiv.symm (some h))).rank = 1 := by
  rw [frameBlocks_sc]; rfl

lemma frameBlocks_rank_of_eq {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    {blk : Fin (frameNumBlocks pf)} :
    (pf.mfr.blockEquiv blk = none → (frameBlocks fsp blk).rank = 2 * pf.m + 1) ∧
    (∀ h : pf.pres.ιH, pf.mfr.blockEquiv blk = some h → (frameBlocks fsp blk).rank = 1) := by
  constructor
  · intro hb; unfold frameBlocks; rw [hb]; rfl
  · intro h hb; unfold frameBlocks; rw [hb]; rfl

/-- Canonical coordinate equivalence `(Fin (2 * m + 1) ⊕ ιH) ≃ (blk : Fin B) × Fin (frameBlocks fsp blk).rank`,
applying **`Fin.rev`** inside the symmetric block `none` so `L_pkt` matches `frameBlocks` (`ShortRows.symMatrix`). -/
def frameColEquiv {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) :
    (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) ≃
      (blk : Fin (frameNumBlocks pf)) × Fin (frameBlocks fsp blk).rank where
  toFun := Sum.elim
    (fun k_idx => ⟨pf.mfr.blockEquiv.symm none, Fin.cast (frameBlocks_rank_sym fsp).symm k_idx.rev⟩)
    (fun h => ⟨pf.mfr.blockEquiv.symm (some h), Fin.cast (frameBlocks_rank_sc fsp h).symm 0⟩)
  invFun := fun ⟨blk, l⟩ =>
    match hb : pf.mfr.blockEquiv blk with
    | none => Sum.inl (Fin.cast ((frameBlocks_rank_of_eq fsp).1 hb) l).rev
    | some h => Sum.inr h
  left_inv := fun col => by
    cases col with
    | inl k_idx =>
      simp only [Sum.elim_inl]
      split
      · rename_i hnone
        have h1 : (Fin.cast ((frameBlocks_rank_of_eq fsp).1 hnone)
            (Fin.cast (frameBlocks_rank_sym fsp).symm k_idx.rev)).rev = k_idx := by
          ext; simp
        exact congrArg Sum.inl h1
      · rename_i h hsome
        simp only [Equiv.apply_symm_apply, reduceCtorEq] at hsome
    | inr h =>
      simp only [Sum.elim_inr]
      split
      · rename_i hnone
        simp only [Equiv.apply_symm_apply, reduceCtorEq] at hnone
      · rename_i h' hsome
        simp only [Equiv.apply_symm_apply, Option.some.injEq] at hsome
        exact congrArg Sum.inr hsome.symm
  right_inv := fun ⟨blk, l⟩ => by
    dsimp only
    split
    · rename_i hnone
      have hblk : pf.mfr.blockEquiv.symm none = blk := by
        rw [← hnone, Equiv.symm_apply_apply]
      refine Sigma.ext hblk ?_
      refine Fin.heq_ext_iff (congrArg (fun b => (frameBlocks fsp b).rank) hblk) |>.mpr ?_
      simp
    · rename_i h hsome
      have hblk : pf.mfr.blockEquiv.symm (some h) = blk := by
        rw [← hsome, Equiv.symm_apply_apply]
      refine Sigma.ext hblk ?_
      refine Fin.heq_ext_iff (congrArg (fun b => (frameBlocks fsp b).rank) hblk) |>.mpr ?_
      have hr : (frameBlocks fsp blk).rank = 1 := (frameBlocks_rank_of_eq fsp).2 h hsome
      have hl : l.val < 1 := hr ▸ l.isLt
      simp; omega

lemma frameColEquiv_fst {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (col : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :
    (frameColEquiv fsp col).1 = blockOfCoord pf.mfr.blockEquiv col := by
  cases col <;> rfl

lemma frameColEquiv_symm_block {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (blk : Fin (frameNumBlocks pf)) (l : Fin (frameBlocks fsp blk).rank) :
    blockOfCoord pf.mfr.blockEquiv ((frameColEquiv fsp).symm ⟨blk, l⟩) = blk := by
  rw [← frameColEquiv_fst fsp, Equiv.apply_symm_apply]

lemma frameColEquiv_symm_sym {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    {blk : Fin (frameNumBlocks pf)} (hb : pf.mfr.blockEquiv blk = none)
    (l : Fin (frameBlocks fsp blk).rank) :
    (frameColEquiv fsp).symm ⟨blk, l⟩ =
      Sum.inl (Fin.cast ((frameBlocks_rank_of_eq fsp).1 hb) l).rev := by
  change (match hb' : pf.mfr.blockEquiv blk with
    | none => Sum.inl (Fin.cast ((frameBlocks_rank_of_eq fsp).1 hb') l).rev
    | some h => Sum.inr h) = _
  split
  · rfl
  · rename_i h hsome; rw [hb] at hsome; cases hsome

lemma frameColEquiv_symm_sc {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    {blk : Fin (frameNumBlocks pf)} {h : pf.pres.ιH} (hb : pf.mfr.blockEquiv blk = some h)
    (l : Fin (frameBlocks fsp blk).rank) :
    (frameColEquiv fsp).symm ⟨blk, l⟩ = Sum.inr h := by
  change (match hb' : pf.mfr.blockEquiv blk with
    | none => Sum.inl (Fin.cast ((frameBlocks_rank_of_eq fsp).1 hb') l).rev
    | some h' => Sum.inr h') = _
  split
  · rename_i hnone; rw [hb] at hnone; cases hnone
  · rename_i h' hsome; rw [hb] at hsome; cases hsome; rfl

/-- Flat coordinate equivalence `Fin (frameTotalRank pf) ≃ Fin (2 * m + 1) ⊕ ιH`, putting the
`Fin.rev`-reindexed symmetric coordinates first (`Fin.castAdd`) and scalar coordinates second (`Fin.natAdd`). -/
def frameFlatEquiv (pf : PresentedFrame spec) :
    Fin (frameTotalRank pf) ≃ (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr Fin.revPerm (Fintype.equivFin pf.pres.ιH).symm)

lemma frameFlatEquiv_castAdd (pf : PresentedFrame spec) (k_rev : Fin (2 * pf.m + 1)) :
    frameFlatEquiv pf (Fin.castAdd (Fintype.card pf.pres.ιH) k_rev) = Sum.inl k_rev.rev := by
  simp [frameFlatEquiv]

lemma frameFlatEquiv_natAdd (pf : PresentedFrame spec) (idx : Fin (Fintype.card pf.pres.ιH)) :
    frameFlatEquiv pf (Fin.natAdd (2 * pf.m + 1) idx) =
      Sum.inr ((Fintype.equivFin pf.pres.ιH).symm idx) := by
  simp [frameFlatEquiv]

/-- Block assignment `yBlock : Fin (frameTotalRank pf) → Fin (frameNumBlocks pf)` for `thm_B4_triportal`. -/
def frameYBlock (pf : PresentedFrame spec) : Fin (frameTotalRank pf) → Fin (frameNumBlocks pf) :=
  fun j => blockOfCoord pf.mfr.blockEquiv (frameFlatEquiv pf j)

lemma frameYBlock_castAdd (pf : PresentedFrame spec) (k_rev : Fin (2 * pf.m + 1)) :
    frameYBlock pf (Fin.castAdd (Fintype.card pf.pres.ιH) k_rev) = pf.mfr.blockEquiv.symm none := by
  simp [frameYBlock, frameFlatEquiv_castAdd, blockOfCoord]

lemma frameYBlock_natAdd (pf : PresentedFrame spec) (idx : Fin (Fintype.card pf.pres.ιH)) :
    frameYBlock pf (Fin.natAdd (2 * pf.m + 1) idx) =
      pf.mfr.blockEquiv.symm (some ((Fintype.equivFin pf.pres.ιH).symm idx)) := by
  simp [frameYBlock, frameFlatEquiv_natAdd, blockOfCoord]

/-- Per-block coordinate equivalence `eB blk : Fin (frameBlocks fsp blk).rank ≃ {j // frameYBlock pf j = blk}`
for `PortalOverlap.thm_B4_triportal`. -/
def frameFlatBlockEquiv {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (blk : Fin (frameNumBlocks pf)) :
    Fin (frameBlocks fsp blk).rank ≃ {j : Fin (frameTotalRank pf) // frameYBlock pf j = blk} where
  toFun l :=
    ⟨(frameFlatEquiv pf).symm ((frameColEquiv fsp).symm ⟨blk, l⟩), by
      dsimp only [frameYBlock]
      rw [Equiv.apply_symm_apply]
      exact frameColEquiv_symm_block fsp blk l⟩
  invFun j :=
    Fin.cast (by
      have h1 : (frameColEquiv fsp (frameFlatEquiv pf j.1)).1 = blk :=
        (frameColEquiv_fst fsp _).trans j.2
      exact congrArg (fun b => (frameBlocks fsp b).rank) h1)
      (frameColEquiv fsp (frameFlatEquiv pf j.1)).2
  left_inv l := by
    apply Fin.ext
    have h1 : frameColEquiv fsp (frameFlatEquiv pf ((frameFlatEquiv pf).symm ((frameColEquiv fsp).symm ⟨blk, l⟩))) =
        ⟨blk, l⟩ := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h2 := congrArg
      (fun p : (b : Fin (frameNumBlocks pf)) × Fin (frameBlocks fsp b).rank => p.2.val) h1
    simpa using h2
  right_inv j := by
    apply Subtype.ext
    have h1 : (frameColEquiv fsp (frameFlatEquiv pf j.1)).1 = blk :=
      (frameColEquiv_fst fsp _).trans j.2
    have hsig : (⟨blk, Fin.cast (congrArg (fun b => (frameBlocks fsp b).rank) h1)
        (frameColEquiv fsp (frameFlatEquiv pf j.1)).2⟩ :
        (b : Fin (frameNumBlocks pf)) × Fin (frameBlocks fsp b).rank) =
        frameColEquiv fsp (frameFlatEquiv pf j.1) := by
      refine Sigma.ext h1.symm ?_
      exact (Fin.heq_ext_iff (congrArg (fun b => (frameBlocks fsp b).rank) h1.symm)).mpr (by simp)
    dsimp only
    rw [hsig, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma frameFlatBlockEquiv_sym {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (k_rev : Fin (2 * pf.m + 1)) :
    (frameFlatBlockEquiv fsp (pf.mfr.blockEquiv.symm none)
      (Fin.cast (frameBlocks_rank_sym fsp).symm k_rev)).1 =
      Fin.castAdd (Fintype.card pf.pres.ιH) k_rev := by
  dsimp only [frameFlatBlockEquiv, Equiv.coe_fn_mk]
  rw [frameColEquiv_symm_sym fsp (Equiv.apply_symm_apply _ _)]
  have hcast : Fin.cast ((frameBlocks_rank_of_eq fsp).1 (Equiv.apply_symm_apply pf.mfr.blockEquiv none))
      (Fin.cast (frameBlocks_rank_sym fsp).symm k_rev) = k_rev := Fin.ext rfl
  rw [hcast]
  apply (frameFlatEquiv pf).injective
  rw [Equiv.apply_symm_apply, frameFlatEquiv_castAdd]

lemma frameFlatBlockEquiv_sc {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (h : pf.pres.ιH) (l : Fin (frameBlocks fsp (pf.mfr.blockEquiv.symm (some h))).rank) :
    (frameFlatBlockEquiv fsp (pf.mfr.blockEquiv.symm (some h)) l).1 =
      Fin.natAdd (2 * pf.m + 1) (Fintype.equivFin pf.pres.ιH h) := by
  dsimp only [frameFlatBlockEquiv, Equiv.coe_fn_mk]
  rw [frameColEquiv_symm_sc fsp (Equiv.apply_symm_apply _ _)]
  apply (frameFlatEquiv pf).injective
  rw [Equiv.apply_symm_apply, frameFlatEquiv_natAdd, Equiv.symm_apply_apply]

/-- Integral symmetric flag matrix with explicit dimension `Fin (2 * pf.m + 1)` (definitionally
equal to `(frameSymBlock fsp).flagMatrix v`). -/
def symFlagMatrixIntFrame (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    Matrix (Fin (2 * pf.m + 1)) (Fin (2 * pf.m + 1)) (𝓞 (EM spec.base pf.M)) :=
  if v ∈ pf.V_set then
    symFlagMatrixInt (2 * pf.m) (fun i j => (flagMatZ pf v i j : 𝓞 (EM spec.base pf.M)))
  else 1

lemma symFlagMatrixIntFrame_coe (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    (symFlagMatrixIntFrame pf v).map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) =
      symMatrix (2 * pf.m) ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M))) := by
  unfold symFlagMatrixIntFrame
  by_cases hv : v ∈ pf.V_set
  · rw [ite_eq_left hv]
    apply Matrix.ext; intro k₁ j₁
    change (symFlagMatrixInt (2 * pf.m) (fun i j => (flagMatZ pf v i j : 𝓞 (EM spec.base pf.M))) k₁ j₁ : EM spec.base pf.M) = _
    rw [symFlagMatrixInt_coe_eq_symMatrix]; rfl
  · rw [ite_eq_right hv]
    have hZ : flagMatZ pf v = 1 := ite_eq_right hv
    rw [hZ, Matrix.map_one (Int.castRingHom (EM spec.base pf.M)) (map_zero _) (map_one _), symMatrix_one]
    exact Matrix.map_one (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) (map_zero _) (map_one _)

lemma frameSymBlock_flagMatrix_apply_eq {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) (k₁ j₁ : Fin (2 * pf.m + 1)) :
    (frameSymBlock fsp).flagMatrix v k₁ j₁ = symFlagMatrixIntFrame pf v k₁ j₁ := rfl

/-- Integral inverse of `(frameSymBlock fsp).flagMatrix v` over `𝓞 (EM spec.base pf.M)`. -/
def symFlagMatrixInvInt (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    Matrix (Fin (2 * pf.m + 1)) (Fin (2 * pf.m + 1)) (𝓞 (EM spec.base pf.M)) :=
  if v ∈ pf.V_set then
    symFlagMatrixInt (2 * pf.m) (fun i j => ((flagMatZ pf v)⁻¹ i j : 𝓞 (EM spec.base pf.M)))
  else 1

lemma symFlagMatrixInvInt_coe (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    (symFlagMatrixInvInt pf v).map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) =
      symMatrix (2 * pf.m) (((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)))⁻¹) := by
  unfold symFlagMatrixInvInt
  by_cases hv : v ∈ pf.V_set
  · rw [ite_eq_left hv]
    have hdetZ : IsUnit (flagMatZ pf v).det := by rw [flagMatZ_det]; exact isUnit_one
    have hFinv : ((flagMatZ pf v)⁻¹).map (Int.castRingHom (EM spec.base pf.M)) =
        ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)))⁻¹ := by
      have hmulZ : flagMatZ pf v * (flagMatZ pf v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetZ
      have hmulE : (flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)) *
          ((flagMatZ pf v)⁻¹).map (Int.castRingHom (EM spec.base pf.M)) = 1 := by
        simpa [map_mul, map_one] using congrArg (RingHom.mapMatrix (Int.castRingHom (EM spec.base pf.M))) hmulZ
      exact (Matrix.inv_eq_right_inv hmulE).symm
    apply Matrix.ext; intro k₁ j₁
    change (symFlagMatrixInt (2 * pf.m) (fun i j => ((flagMatZ pf v)⁻¹ i j : 𝓞 (EM spec.base pf.M))) k₁ j₁ : EM spec.base pf.M) = _
    rw [symFlagMatrixInt_coe_eq_symMatrix, ← hFinv]
    congr 1
  · rw [ite_eq_right hv]
    have hZ : flagMatZ pf v = 1 := ite_eq_right hv
    rw [hZ, Matrix.map_one (Int.castRingHom (EM spec.base pf.M)) (map_zero _) (map_one _),
      Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Matrix (Fin 2) (Fin 2) (EM spec.base pf.M))),
      symMatrix_one]
    exact Matrix.map_one (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) (map_zero _) (map_one _)

private lemma matrix_reindex_mul {m n R : Type*} [Fintype m] [Fintype n] [Semiring R]
    (e : m ≃ n) (A B : Matrix m m R) :
    (A.reindex e e) * (B.reindex e e) = (A * B).reindex e e := by
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun k => A (e.symm i) k * B k (e.symm j))

private lemma matrix_reindex_one {m n R : Type*} [DecidableEq m] [DecidableEq n] [Zero R] [One R]
    (e : m ≃ n) : (1 : Matrix m m R).reindex e e = 1 := by
  apply Matrix.ext; intro i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e.symm.injective.eq_iff]

lemma symFlagMatrix_mul_inv (pf : PresentedFrame spec)
    (v : FinPlace (EM spec.base pf.M)) :
    symFlagMatrixIntFrame pf v * symFlagMatrixInvInt pf v = 1 := by
  apply Matrix.ext; intro k₁ j₁
  apply RingOfIntegers.coe_injective
  have h1 : ((symFlagMatrixIntFrame pf v * symFlagMatrixInvInt pf v).map
      (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))) = 1 := by
    have hmul : (symFlagMatrixIntFrame pf v * symFlagMatrixInvInt pf v).map
        (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) =
      (symFlagMatrixIntFrame pf v).map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) *
        (symFlagMatrixInvInt pf v).map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) :=
      (RingHom.mapMatrix (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))).map_mul _ _
    rw [hmul, symFlagMatrixIntFrame_coe, symFlagMatrixInvInt_coe, ← symMatrix_mul]
    have hdet : IsUnit ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M))).det := by
      change IsUnit ((Int.castRingHom (EM spec.base pf.M)).mapMatrix (flagMatZ pf v)).det
      rw [← RingHom.map_det, flagMatZ_det, map_one]; exact isUnit_one
    rw [Matrix.mul_nonsing_inv _ hdet, symMatrix_one]
  have h2 := congrArg (fun M => M k₁ j₁) h1
  simpa [Matrix.map_apply, Matrix.one_apply] using h2

lemma symFlagMatrixInv_mul (pf : PresentedFrame spec)
    (v : FinPlace (EM spec.base pf.M)) :
    symFlagMatrixInvInt pf v * symFlagMatrixIntFrame pf v = 1 := by
  apply Matrix.ext; intro k₁ j₁
  apply RingOfIntegers.coe_injective
  have h1 : ((symFlagMatrixInvInt pf v * symFlagMatrixIntFrame pf v).map
      (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))) = 1 := by
    have hmul : (symFlagMatrixInvInt pf v * symFlagMatrixIntFrame pf v).map
        (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) =
      (symFlagMatrixInvInt pf v).map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) *
        (symFlagMatrixIntFrame pf v).map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) :=
      (RingHom.mapMatrix (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))).map_mul _ _
    rw [hmul, symFlagMatrixInvInt_coe, symFlagMatrixIntFrame_coe, ← symMatrix_mul]
    have hdet : IsUnit ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M))).det := by
      change IsUnit ((Int.castRingHom (EM spec.base pf.M)).mapMatrix (flagMatZ pf v)).det
      rw [← RingHom.map_det, flagMatZ_det, map_one]; exact isUnit_one
    rw [Matrix.nonsing_inv_mul _ hdet, symMatrix_one]
  have h2 := congrArg (fun M => M k₁ j₁) h1
  simpa [Matrix.map_apply, Matrix.one_apply] using h2

/-- Flat block-diagonal integral flag matrix `F_v` on `Fin (frameTotalRank pf)` for `thm_B4_triportal`:
`symFlagMatrixIntFrame pf v` on the symmetric coordinates and `1` on the scalar coordinates. -/
def frameFlagMatFlat (pf : PresentedFrame spec)
    (v : FinPlace (EM spec.base pf.M)) :
    Matrix (Fin (frameTotalRank pf)) (Fin (frameTotalRank pf)) (𝓞 (EM spec.base pf.M)) :=
  (Matrix.fromBlocks (symFlagMatrixIntFrame pf v) 0 0
    (1 : Matrix (Fin (Fintype.card pf.pres.ιH)) (Fin (Fintype.card pf.pres.ιH)) (𝓞 (EM spec.base pf.M)))).reindex
    finSumFinEquiv finSumFinEquiv

/-- Flat block-diagonal inverse flag matrix `F_inv` on `Fin (frameTotalRank pf)` for `thm_B4_triportal`. -/
def frameFlagMatInvFlat (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) :
    Matrix (Fin (frameTotalRank pf)) (Fin (frameTotalRank pf)) (𝓞 (EM spec.base pf.M)) :=
  (Matrix.fromBlocks (symFlagMatrixInvInt pf v) 0 0
    (1 : Matrix (Fin (Fintype.card pf.pres.ιH)) (Fin (Fintype.card pf.pres.ιH)) (𝓞 (EM spec.base pf.M)))).reindex
    finSumFinEquiv finSumFinEquiv

lemma frameFlagMatFlat_mul_inv (pf : PresentedFrame spec)
    (v : FinPlace (EM spec.base pf.M)) :
    frameFlagMatFlat pf v * frameFlagMatInvFlat pf v = 1 := by
  unfold frameFlagMatFlat frameFlagMatInvFlat
  rw [matrix_reindex_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
  rw [symFlagMatrix_mul_inv pf v, Matrix.fromBlocks_one, matrix_reindex_one]

lemma frameFlagMatInvFlat_mul (pf : PresentedFrame spec)
    (v : FinPlace (EM spec.base pf.M)) :
    frameFlagMatInvFlat pf v * frameFlagMatFlat pf v = 1 := by
  unfold frameFlagMatFlat frameFlagMatInvFlat
  rw [matrix_reindex_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
  rw [symFlagMatrixInv_mul pf v, Matrix.fromBlocks_one, matrix_reindex_one]

/-- Flat flag weights `w_y : Fin (frameTotalRank pf) → ℝ` matching `(frameBlocks fsp blk).flagWeights v`. -/
def frameFlagWeightsFlat {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) : Fin (frameTotalRank pf) → ℝ :=
  Fin.addCases (fun k_rev => (frameSymBlock fsp).flagWeights v k_rev) (fun _ => 0)

private lemma frameBlocks_flagWeights_sym {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) (k_rev : Fin (2 * pf.m + 1)) :
    (frameBlocks fsp (pf.mfr.blockEquiv.symm none)).flagWeights v
      (Fin.cast (frameBlocks_rank_sym fsp).symm k_rev) =
      (frameSymBlock fsp).flagWeights v k_rev := by
  have h : ∀ (B : AdmissibleBlock (EM spec.base pf.M) (Fin fsp.N_part)) (hB : B = frameSymBlock fsp)
      (hr : B.rank = 2 * pf.m + 1),
      B.flagWeights v (Fin.cast hr.symm k_rev) = (frameSymBlock fsp).flagWeights v k_rev := by
    rintro B rfl hr; rfl
  exact h _ (frameBlocks_sym fsp) (frameBlocks_rank_sym fsp)

private lemma frameBlocks_flagWeights_sc {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) (h₀ : pf.pres.ιH)
    (j : Fin (frameBlocks fsp (pf.mfr.blockEquiv.symm (some h₀))).rank) :
    (frameBlocks fsp (pf.mfr.blockEquiv.symm (some h₀))).flagWeights v j = 0 := by
  revert j; rw [frameBlocks_sc fsp h₀]; intro _; rfl

lemma frameFlagWeightsFlat_blockEquiv {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) (blk : Fin (frameNumBlocks pf))
    (j : Fin (frameBlocks fsp blk).rank) :
    frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp blk j).1 =
      (frameBlocks fsp blk).flagWeights v j := by
  cases hb : pf.mfr.blockEquiv blk with
  | none =>
    have hblk : blk = pf.mfr.blockEquiv.symm none := (Equiv.eq_symm_apply _).mpr hb
    subst hblk
    let k_rev : Fin (2 * pf.m + 1) := Fin.cast (frameBlocks_rank_sym fsp) j
    have hj : j = Fin.cast (frameBlocks_rank_sym fsp).symm k_rev := Fin.ext rfl
    rw [hj, frameFlatBlockEquiv_sym fsp k_rev]
    simp only [frameFlagWeightsFlat, Fin.addCases_left]
    exact (frameBlocks_flagWeights_sym fsp v k_rev).symm
  | some h₀ =>
    have hblk : blk = pf.mfr.blockEquiv.symm (some h₀) := (Equiv.eq_symm_apply _).mpr hb
    subst hblk
    rw [frameFlatBlockEquiv_sc fsp h₀ j]
    simp only [frameFlagWeightsFlat, Fin.addCases_right]
    exact (frameBlocks_flagWeights_sc fsp v h₀ j).symm

/-- Integral packet matrix `L_pkt` indexed by `(j : pf.pres.ιP, blk : Fin B, l : Fin (frameBlocks fsp blk).rank)`
with **`Fin.rev`** on the symmetric block `none`, built from an integral graph scaling `(a, ha_int)`. -/
def L_pkt {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col) :
    pf.pres.ιP → ∀ blk : Fin (frameNumBlocks pf), Fin (frameBlocks fsp blk).rank → 𝓞 (EM spec.base pf.M) :=
  fun j blk l => (ha_int j ((frameColEquiv fsp).symm ⟨blk, l⟩)).choose

lemma L_pkt_coe {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    (j : pf.pres.ιP) (blk : Fin (frameNumBlocks pf)) (l : Fin (frameBlocks fsp blk).rank) :
    (L_pkt fsp a ha_int j blk l : EM spec.base pf.M) =
      (a j : EM spec.base pf.M) * pf.mfr.M j ((frameColEquiv fsp).symm ⟨blk, l⟩) := by
  have h := (ha_int j ((frameColEquiv fsp).symm ⟨blk, l⟩)).choose_spec
  exact h.trans (by rw [pf.hframe_rows])

/-- `Fin |ιP|`-indexed version of `L_pkt` for `NeutralSub.filteredJetSupply_of_triangularization`. -/
def L_pkt_fin {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col) :
    Fin (Fintype.card pf.pres.ιP) →
      ∀ blk : Fin (frameNumBlocks pf), Fin (frameBlocks fsp blk).rank → 𝓞 (EM spec.base pf.M) :=
  fun j => L_pkt fsp a ha_int ((Fintype.equivFin pf.pres.ιP).symm j)

/-- Flat `Fin |ιP| × Fin (frameTotalRank pf)` integral packet matrix `L_row` for `PortalOverlap.thm_B4_triportal`. -/
def L_pkt_flat {pf : PresentedFrame spec} (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col) :
    Fin (Fintype.card pf.pres.ιP) → Fin (frameTotalRank pf) → 𝓞 (EM spec.base pf.M) :=
  fun j col => (ha_int ((Fintype.equivFin pf.pres.ιP).symm j) (frameFlatEquiv pf col)).choose

lemma L_pkt_flat_coe {pf : PresentedFrame spec} (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    (j : Fin (Fintype.card pf.pres.ιP)) (col : Fin (frameTotalRank pf)) :
    (L_pkt_flat a ha_int j col : EM spec.base pf.M) =
      (a ((Fintype.equivFin pf.pres.ιP).symm j) : EM spec.base pf.M) *
        pf.mfr.M ((Fintype.equivFin pf.pres.ιP).symm j) (frameFlatEquiv pf col) := by
  have h := (ha_int ((Fintype.equivFin pf.pres.ιP).symm j) (frameFlatEquiv pf col)).choose_spec
  exact h.trans (by rw [pf.hframe_rows])

/-! ### 4.2 Triangularization Bridge `frame_htri` (for `NeutralSub.filteredJetSupply_of_triangularization`) -/

private lemma sum_dite_zero_eq_subtype {α M : Type*} [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] (f : {a : α // p a} → M) :
    (∑ a : α, if h : p a then f ⟨a, h⟩ else 0) = ∑ x : {a : α // p a}, f x := by
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun a _ => ⟨a.1, (Finset.mem_filter.mp a.2).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : {a : α // p a} → α) h))
    (fun x _ => ⟨⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, Finset.mem_attach _ _, rfl⟩)
    (fun _ _ => rfl)

private lemma frameBlocks_leadOrders_sym {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ))
    (hcnt : (frameBlocks fsp (pf.mfr.blockEquiv.symm none)).leadCount = 2 * pf.m + 1)
    (k_lead : Fin (frameBlocks fsp (pf.mfr.blockEquiv.symm none)).leadCount) :
    (frameBlocks fsp (pf.mfr.blockEquiv.symm none)).leadOrders i g k_lead =
      (frameSymBlock fsp).leadOrders i g (Fin.cast hcnt k_lead) := by
  revert hcnt k_lead; rw [frameBlocks_sym fsp]; intro _ _; rfl

private lemma frameBlocks_leadRows_sym {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ))
    (hcnt : (frameBlocks fsp (pf.mfr.blockEquiv.symm none)).leadCount = 2 * pf.m + 1)
    (hrank : (frameBlocks fsp (pf.mfr.blockEquiv.symm none)).rank = 2 * pf.m + 1)
    (k_lead : Fin (frameBlocks fsp (pf.mfr.blockEquiv.symm none)).leadCount)
    (l : Fin (frameBlocks fsp (pf.mfr.blockEquiv.symm none)).rank) :
    (frameBlocks fsp (pf.mfr.blockEquiv.symm none)).leadRows i g k_lead l =
      (frameSymBlock fsp).leadRows i g (Fin.cast hcnt k_lead) (Fin.cast hrank l) := by
  revert hcnt hrank k_lead l; rw [frameBlocks_sym fsp]; intro _ _ _ _; rfl

private lemma frameBlocks_leadOrders_sc {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (h₀ : pf.pres.ιH) (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ))
    (k_lead : Fin (frameBlocks fsp (pf.mfr.blockEquiv.symm (some h₀))).leadCount) :
    (frameBlocks fsp (pf.mfr.blockEquiv.symm (some h₀))).leadOrders i g k_lead = fsp.qScNat i g h₀ := by
  revert k_lead; rw [frameBlocks_sc fsp h₀]; intro _; rfl

private lemma frameBlocks_leadRows_sc {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (h₀ : pf.pres.ιH) (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ))
    (k_lead : Fin (frameBlocks fsp (pf.mfr.blockEquiv.symm (some h₀))).leadCount)
    (l : Fin (frameBlocks fsp (pf.mfr.blockEquiv.symm (some h₀))).rank) :
    (frameBlocks fsp (pf.mfr.blockEquiv.symm (some h₀))).leadRows i g k_lead l = 1 := by
  revert k_lead l; rw [frameBlocks_sc fsp h₀]; intro _ _; rfl

/-- Canonical midpoint of piece `i` in `fsp.part`. -/
def pieceMid {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) (i : Fin fsp.N_part) : ℝ :=
  ((fsp.part.piece i).lo + (fsp.part.piece i).hi) / 2

lemma pieceMid_mem {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) (i : Fin fsp.N_part) :
    pieceMid fsp i ∈ (fsp.part.piece i : Set ℝ) := by
  rw [Band.coe_eq]
  have hlt := (fsp.part.piece i).lt
  exact ⟨by unfold pieceMid; linarith, by unfold pieceMid; linarith⟩

lemma pieceMid_inside_core {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    {i : Fin fsp.N_part} {c₀ : Fin pf.q.N} (hc : fsp.coreOf i = some c₀) :
    FilteredExchange.Inside pf.q.core (pieceMid fsp i) c₀ := by
  have hmem := pieceMid_mem fsp i
  rw [Band.coe_eq] at hmem
  have hsub := fsp.hcore_some i c₀ hc
  exact ⟨hsub.1.trans hmem.1, hmem.2.trans_le hsub.2⟩

lemma pieceMid_not_inside_core {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    {i : Fin fsp.N_part} (hc : fsp.coreOf i = none) :
    ¬ ∃ c₀ : Fin pf.q.N, FilteredExchange.Inside pf.q.core (pieceMid fsp i) c₀ := by
  rintro ⟨c₀, h1, h2⟩
  have hmem := pieceMid_mem fsp i
  rw [Band.coe_eq] at hmem
  obtain ⟨hm1, hm2⟩ := hmem
  rcases fsp.hcore_none i hc c₀ with hle | hge
  · linarith
  · linarith

/-- **Triangularization Bridge (`frame_htri`):** from `pf.mfr.levelTri`, every active leading
restriction of `frameBlocks fsp` at `(blk, i, g, k_lead)` is a filtration-preserving linear
combination of the integral packet rows `L_pkt_fin fsp a ha_int` modulo strictly earlier blocks
`h' < blk`, directly satisfying the `htri` hypothesis of `NeutralSub.filteredJetSupply_of_triangularization`! -/
theorem frame_htri {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col) :
    ∀ (blk : Fin (frameNumBlocks pf)) (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ))
      (k_lead : Fin (frameBlocks fsp blk).leadCount),
      1 ≤ (frameBlocks fsp blk).leadOrders i g k_lead →
      ∃ (b : Fin (Fintype.card pf.pres.ιP) → EM spec.base pf.M)
        (lower : ∀ h' : {h' : Fin (frameNumBlocks pf) // h' < blk},
          Fin (frameBlocks fsp h'.1).rank → EM spec.base pf.M),
        (∀ p_idx : Fin (Fintype.card pf.pres.ιP),
          fsp.qPktNat i g ((Fintype.equivFin pf.pres.ιP).symm p_idx) <
            (frameBlocks fsp blk).leadOrders i g k_lead → b p_idx = 0) ∧
        (∀ y_vec : ∀ h' : Fin (frameNumBlocks pf), Fin (frameBlocks fsp h').rank → EM spec.base pf.M,
          ∑ p_idx : Fin (Fintype.card pf.pres.ιP), b p_idx *
            (∑ h' : Fin (frameNumBlocks pf), ∑ l : Fin (frameBlocks fsp h').rank,
              (L_pkt_fin fsp a ha_int p_idx h' l : EM spec.base pf.M) * y_vec h' l) =
          (∑ l : Fin (frameBlocks fsp blk).rank,
            (frameBlocks fsp blk).leadRows i g k_lead l * y_vec blk l) +
            ∑ h' : {h' : Fin (frameNumBlocks pf) // h' < blk}, ∑ l : Fin (frameBlocks fsp h'.1).rank,
              lower h' l * y_vec h'.1 l) := by
  intro blk i g k_lead hq_pos
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  let eP := Fintype.equivFin pf.pres.ιP
  let u_i : ℝ := pieceMid fsp i
  have hu_mem : u_i ∈ (fsp.part.piece i : Set ℝ) := pieceMid_mem fsp i
  let q_l : ℕ := (frameBlocks fsp blk).leadOrders i g k_lead
  have hql_pos : (0 : ℝ) < (q_l : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨_eTri, T, _Tinv, _hTT, _hTT', _hdet, hup, hdiag⟩ := pf.mfr.levelTri (eG g) u_i (q_l : ℝ) hql_pos
  have ha_coe_ne : ∀ p : pf.pres.ιP, (a p : EM spec.base pf.M) ≠ 0 := fun p =>
    RingOfIntegers.coe_ne_zero_iff.mpr (ha_ne p)
  have hqpkt_u : ∀ p : pf.pres.ιP, pf.pres.q_pkt p (eG g) u_i = (fsp.qPktNat i g p : ℝ) := fun p =>
    fsp.hqPkt_on i g p u_i hu_mem
  -- Common linear-algebra reduction once we pick the active output row `j_out` of `T` in block `blk`!
  let colBlk : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH → Fin (frameNumBlocks pf) :=
    Sum.elim (fun _ => pf.mfr.blockEquiv.symm none) (fun h => pf.mfr.blockEquiv.symm (some h))
  let inAct := {p : pf.pres.ιP // (q_l : ℝ) ≤ pf.pres.q_pkt p (eG g) u_i}
  let outSym := {k_idx : Fin (2 * pf.m + 1) // (q_l : ℝ) ≤
    symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u_i}
  let outRes := {h : pf.pres.ιH // (q_l : ℝ) ≤ pf.pres.q_sc h (eG g) u_i}
  let outBlk : outSym ⊕ outRes → Fin (frameNumBlocks pf) :=
    Sum.elim (fun _ => pf.mfr.blockEquiv.symm none) (fun h => pf.mfr.blockEquiv.symm (some h.1))
  let leadMono : Matrix outSym (Fin (2 * pf.m + 1)) (EM spec.base pf.M) :=
    if hi : ∃ c₀, FilteredExchange.Inside pf.q.core u_i c₀ then
      Matrix.of fun k_idx col => symPowMat (2 * pf.m) (pf.P_cls (pf.c.cls (eG g, hi.choose))) k_idx.1 col
    else 0
  let E_in : Matrix inAct pf.pres.ιP (EM spec.base pf.M) := MetricFlag.stdRows (Subtype.val : inAct → pf.pres.ιP)
  let E_out : Matrix (outSym ⊕ outRes) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (EM spec.base pf.M) :=
    Matrix.fromBlocks leadMono 0 0 (MetricFlag.stdRows (Subtype.val : outRes → pf.pres.ιH))
  have hreduce : ∀ (j_out : outSym ⊕ outRes), outBlk j_out = blk →
      (∀ l : Fin (frameBlocks fsp blk).rank,
        E_out j_out ((frameColEquiv fsp).symm ⟨blk, l⟩) =
          (frameBlocks fsp blk).leadRows i g k_lead l) →
      ∃ (b : Fin (Fintype.card pf.pres.ιP) → EM spec.base pf.M)
        (lower : ∀ h' : {h' : Fin (frameNumBlocks pf) // h' < blk},
          Fin (frameBlocks fsp h'.1).rank → EM spec.base pf.M),
        (∀ p_idx : Fin (Fintype.card pf.pres.ιP),
          fsp.qPktNat i g (eP.symm p_idx) < q_l → b p_idx = 0) ∧
        (∀ y_vec : ∀ h' : Fin (frameNumBlocks pf), Fin (frameBlocks fsp h').rank → EM spec.base pf.M,
          ∑ p_idx : Fin (Fintype.card pf.pres.ιP), b p_idx *
            (∑ h' : Fin (frameNumBlocks pf), ∑ l : Fin (frameBlocks fsp h').rank,
              (L_pkt_fin fsp a ha_int p_idx h' l : EM spec.base pf.M) * y_vec h' l) =
          (∑ l : Fin (frameBlocks fsp blk).rank,
            (frameBlocks fsp blk).leadRows i g k_lead l * y_vec blk l) +
            ∑ h' : {h' : Fin (frameNumBlocks pf) // h' < blk}, ∑ l : Fin (frameBlocks fsp h'.1).rank,
              lower h' l * y_vec h'.1 l) := by
    intro j_out hj_blk hj_lead
    let b : Fin (Fintype.card pf.pres.ιP) → EM spec.base pf.M := fun p_idx =>
      let p := eP.symm p_idx
      if hp : (q_l : ℝ) ≤ pf.pres.q_pkt p (eG g) u_i then
        T j_out ⟨p, hp⟩ * (a p : EM spec.base pf.M)⁻¹
      else 0
    let lower : ∀ h' : {h' : Fin (frameNumBlocks pf) // h' < blk},
        Fin (frameBlocks fsp h'.1).rank → EM spec.base pf.M := fun h' l =>
      (T * (E_in * pf.mfr.M)) j_out ((frameColEquiv fsp).symm ⟨h'.1, l⟩)
    refine ⟨b, lower, ?_, ?_⟩
    · intro p_idx hlt
      dsimp only [b]
      have hnot : ¬ ((q_l : ℝ) ≤ pf.pres.q_pkt (eP.symm p_idx) (eG g) u_i) := by
        rw [hqpkt_u]; exact_mod_cast not_le.mpr hlt
      exact dite_eq_right hnot
    · intro y_vec
      -- Rewrite LHS by swapping `p_idx` and `(h', l)`, and cancelling `(a p)⁻¹ * (a p) = 1`!
      have hlhs :
          (∑ p_idx : Fin (Fintype.card pf.pres.ιP), b p_idx *
            (∑ h' : Fin (frameNumBlocks pf), ∑ l : Fin (frameBlocks fsp h').rank,
              (L_pkt_fin fsp a ha_int p_idx h' l : EM spec.base pf.M) * y_vec h' l)) =
          ∑ h' : Fin (frameNumBlocks pf), ∑ l : Fin (frameBlocks fsp h').rank,
            (T * (E_in * pf.mfr.M)) j_out ((frameColEquiv fsp).symm ⟨h', l⟩) * y_vec h' l := by
        have hswap :
            (∑ p_idx : Fin (Fintype.card pf.pres.ιP), b p_idx *
              (∑ h' : Fin (frameNumBlocks pf), ∑ l : Fin (frameBlocks fsp h').rank,
                (L_pkt_fin fsp a ha_int p_idx h' l : EM spec.base pf.M) * y_vec h' l)) =
            ∑ h' : Fin (frameNumBlocks pf), ∑ l : Fin (frameBlocks fsp h').rank,
              (∑ p_idx : Fin (Fintype.card pf.pres.ιP),
                b p_idx * (L_pkt_fin fsp a ha_int p_idx h' l : EM spec.base pf.M)) * y_vec h' l := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p_idx _ => by ring
        rw [hswap]
        refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun l _ => ?_
        congr 1
        let col := (frameColEquiv fsp).symm ⟨h', l⟩
        rw [← Equiv.sum_comp eP]
        have hterm : ∀ p : pf.pres.ιP,
            b (eP p) * (L_pkt_fin fsp a ha_int (eP p) h' l : EM spec.base pf.M) =
              if hp : (q_l : ℝ) ≤ pf.pres.q_pkt p (eG g) u_i then
                T j_out ⟨p, hp⟩ * pf.mfr.M p col
              else 0 := fun p => by
          dsimp only [b, L_pkt_fin]
          rw [Equiv.symm_apply_apply, L_pkt_coe]
          split_ifs with hp
          · rw [mul_assoc, inv_mul_cancel_left₀ (ha_coe_ne p)]
          · rw [zero_mul]
        simp_rw [hterm]
        have hEM : ∀ x : inAct, (E_in * pf.mfr.M) x col = pf.mfr.M x.1 col := fun x => by
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single x.1]
          · simp [E_in, MetricFlag.stdRows]
          · intro y _ hy; simp [E_in, MetricFlag.stdRows, hy.symm]
          · intro h; exact absurd (Finset.mem_univ x.1) h
        rw [Matrix.mul_apply]
        exact (sum_dite_zero_eq_subtype (fun p : pf.pres.ιP => (q_l : ℝ) ≤ pf.pres.q_pkt p (eG g) u_i)
          (fun x => T j_out x * pf.mfr.M x.1 col)).trans
          (Finset.sum_congr rfl fun x _ => by rw [hEM x])
      rw [hlhs]
      -- Split `∑ h' : Fin B` into `h' = blk`, `h' < blk`, and `blk < h'` (which vanishes by `hup`!).
      have hgt0 : ∀ h' : Fin (frameNumBlocks pf), blk < h' →
          ∑ l : Fin (frameBlocks fsp h').rank,
            (T * (E_in * pf.mfr.M)) j_out ((frameColEquiv fsp).symm ⟨h', l⟩) * y_vec h' l = 0 := by
        intro h' hlt
        refine Finset.sum_eq_zero fun l _ => ?_
        have hcol_blk : colBlk ((frameColEquiv fsp).symm ⟨h', l⟩) = h' :=
          frameColEquiv_symm_block fsp h' l
        have h0 := hup j_out ((frameColEquiv fsp).symm ⟨h', l⟩) (by
          change outBlk j_out < colBlk ((frameColEquiv fsp).symm ⟨h', l⟩)
          rw [hj_blk, hcol_blk]; exact hlt)
        rw [h0, zero_mul]
      have hdiag_eq :
          (∑ l : Fin (frameBlocks fsp blk).rank,
            (T * (E_in * pf.mfr.M)) j_out ((frameColEquiv fsp).symm ⟨blk, l⟩) * y_vec blk l) =
          ∑ l : Fin (frameBlocks fsp blk).rank,
            (frameBlocks fsp blk).leadRows i g k_lead l * y_vec blk l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        have hcol_blk : colBlk ((frameColEquiv fsp).symm ⟨blk, l⟩) = blk :=
          frameColEquiv_symm_block fsp blk l
        have hdeq : ((fun _ => pf.mfr.blockEquiv.symm none) ⊕ᵥ fun h : outRes => pf.mfr.blockEquiv.symm (some h.1)) j_out =
            ((fun _ => pf.mfr.blockEquiv.symm none) ⊕ᵥ fun h : pf.pres.ιH => pf.mfr.blockEquiv.symm (some h))
              ((frameColEquiv fsp).symm ⟨blk, l⟩) := by
          change outBlk j_out = colBlk ((frameColEquiv fsp).symm ⟨blk, l⟩)
          rw [hj_blk, hcol_blk]
        rw [hdiag j_out ((frameColEquiv fsp).symm ⟨blk, l⟩) hdeq]
        change E_out j_out ((frameColEquiv fsp).symm ⟨blk, l⟩) * y_vec blk l = _
        rw [hj_lead l]
      have hsplit :
          (∑ h' : Fin (frameNumBlocks pf), ∑ l : Fin (frameBlocks fsp h').rank,
            (T * (E_in * pf.mfr.M)) j_out ((frameColEquiv fsp).symm ⟨h', l⟩) * y_vec h' l) =
          (∑ l : Fin (frameBlocks fsp blk).rank,
            (T * (E_in * pf.mfr.M)) j_out ((frameColEquiv fsp).symm ⟨blk, l⟩) * y_vec blk l) +
          ∑ h' ∈ Finset.univ.filter (fun h' : Fin (frameNumBlocks pf) => h' < blk),
            ∑ l : Fin (frameBlocks fsp h').rank,
              (T * (E_in * pf.mfr.M)) j_out ((frameColEquiv fsp).symm ⟨h', l⟩) * y_vec h' l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ blk)]
        congr 1
        symm
        refine Finset.sum_subset (fun h' hh' =>
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh').2.ne, Finset.mem_univ _⟩)
          fun h' hh' hnot => ?_
        have hne : h' ≠ blk := (Finset.mem_erase.mp hh').1
        have hnotlt : ¬ (h' < blk) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact hgt0 h' (lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm)
      rw [hsplit, hdiag_eq]
      congr 1
      exact Finset.sum_subtype (Finset.univ.filter (fun h' : Fin (frameNumBlocks pf) => h' < blk))
        (p := fun h' => h' < blk) (fun h' => by simp)
        (fun h' => ∑ l : Fin (frameBlocks fsp h').rank,
          (T * (E_in * pf.mfr.M)) j_out ((frameColEquiv fsp).symm ⟨h', l⟩) * y_vec h' l)
  -- Now split on whether `blk` is the symmetric block `none` or a scalar block `some h₀`!
  cases hb : pf.mfr.blockEquiv blk with
  | none =>
    have hblk_eq : blk = pf.mfr.blockEquiv.symm none := (Equiv.eq_symm_apply _).mpr hb
    have hleadCnt : (frameBlocks fsp blk).leadCount = 2 * pf.m + 1 := by
      unfold frameBlocks; rw [hb]; rfl
    let k_rev : Fin (2 * pf.m + 1) := Fin.cast hleadCnt k_lead
    have hq_l_eq : q_l = fsp.qSymNat i k_rev.rev := by
      dsimp only [q_l]
      have hcast_eq : (frameBlocks fsp blk).leadOrders i g k_lead =
          (frameSymBlock fsp).leadOrders i g k_rev := by
        dsimp only [k_rev]
        subst hblk_eq
        exact frameBlocks_leadOrders_sym fsp i g hleadCnt k_lead
      rw [hcast_eq, fsp.hqSym_eq i k_rev.rev, Fin.val_rev]
      dsimp only [frameSymBlock, AdmissibleBlock.leadOrders, frameSymData]
      have hk := k_rev.isLt
      have hsub : 2 * pf.m + 1 - (k_rev.val + 1) = 2 * pf.m - k_rev.val := by omega
      rw [hsub]; ring
    -- Since `1 ≤ q_l = fsp.qSymNat i k_rev.rev`, `fsp.coreOf i` must be `some c₀`!
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin pf.q.N, fsp.coreOf i = some c₀ := by
      cases hco : fsp.coreOf i with
      | some c₀ => exact ⟨c₀, rfl⟩
      | none =>
        exfalso
        have ht0 : fsp.tNat i = 0 := by rw [fsp.htNat_core, hco]; rfl
        have ha0 : fsp.aNat i = 0 := by rw [fsp.haNat_core, hco]; rfl
        have hq0 : q_l = 0 := by rw [hq_l_eq, fsp.hqSym_eq, ht0, ha0]; simp
        omega
    have hins : ∃ c₁ : Fin pf.q.N, FilteredExchange.Inside pf.q.core u_i c₁ := ⟨c₀, pieceMid_inside_core fsp hc₀⟩
    have hmem_outSym : (q_l : ℝ) ≤
        symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_rev.rev (eG g) u_i := by
      rw [fsp.hqSym_on i g k_rev.rev u_i hu_mem, hq_l_eq]
    refine hreduce (Sum.inl ⟨k_rev.rev, hmem_outSym⟩) hblk_eq.symm fun l => ?_
    rw [frameColEquiv_symm_sym fsp hb l]
    dsimp only [E_out, Matrix.fromBlocks_apply₁₁, leadMono]
    rw [dite_eq_left hins, Matrix.of_apply]
    let l_rev : Fin (2 * pf.m + 1) := Fin.cast ((frameBlocks_rank_of_eq fsp).1 hb) l
    change symPowMat (2 * pf.m) (pf.P_cls (pf.c.cls (eG g, hins.choose))) k_rev.rev l_rev.rev = _
    rw [← symMatrix_eq_symPowMat_rev, ← frameSymData_slotBasis_eq_P_cls fsp i g hins.choose]
    have hlr : (frameBlocks fsp blk).leadRows i g k_lead l =
        (frameSymBlock fsp).leadRows i g k_rev l_rev := by
      dsimp only [k_rev, l_rev]
      subst hblk_eq
      exact frameBlocks_leadRows_sym fsp i g hleadCnt ((frameBlocks_rank_of_eq fsp).1 hb) k_lead l
    rw [hlr]
    exact (symMonomial_eq_symMatrix (2 * pf.m) ((frameSymData fsp).slotBasis i g) k_rev l_rev).symm
  | some h₀ =>
    have hblk_eq : blk = pf.mfr.blockEquiv.symm (some h₀) := (Equiv.eq_symm_apply _).mpr hb
    have hq_l_eq : q_l = fsp.qScNat i g h₀ := by
      dsimp only [q_l]
      subst hblk_eq
      exact frameBlocks_leadOrders_sc fsp h₀ i g k_lead
    have hmem_outRes : (q_l : ℝ) ≤ pf.pres.q_sc h₀ (eG g) u_i := by
      rw [fsp.hqSc_on i g h₀ u_i hu_mem, hq_l_eq]
    refine hreduce (Sum.inr ⟨h₀, hmem_outRes⟩) hblk_eq.symm fun l => ?_
    rw [frameColEquiv_symm_sc fsp hb l]
    dsimp only [E_out, Matrix.fromBlocks_apply₂₂, MetricFlag.stdRows, Matrix.of_apply]
    rw [ite_eq_left rfl]
    subst hblk_eq
    exact (frameBlocks_leadRows_sc fsp h₀ i g k_lead l).symm

/-! ### 4.3 Portal Row-Change Construction (`R_piece`, `M_chg`, `reqNew`, `reqLead`, and `thm_B4_triportal` Bridge) -/

local instance {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (I : Ideal (SCoef p K)) :
    AddCommGroup (SCoef p K ⧸ I) :=
  Submodule.Quotient.addCommGroup I

local instance {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (I : Ideal (SCoef p K)) :
    Module (SCoef p K) (SCoef p K ⧸ I) :=
  Submodule.Quotient.module I

local instance {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    AddCommGroup (LocalTarget (p := p) (K := K) req) :=
  Pi.addCommGroup

local instance {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {α : Type*} {r : ℕ} (req : LocalReq p K α r) :
    Module (SCoef p K) (LocalTarget (p := p) (K := K) req) :=
  Pi.module _ _ _

/-- Polymorphic index-reindexing invariance of `LocalReq.Indep`, `totalOrder`, `localColengthVal`,
and `localColength` across any equivalence `e : α ≃ β` (and rank cast `hr : r₁ = r₂`). -/
private lemma localColength_reindex_equiv
    {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {α β : Type*} [Fintype α] [Fintype β] {r : ℕ}
    (e : α ≃ β) (req₁ : LocalReq p K α r) (req₂ : LocalReq p K β r)
    (hslot : ∀ a, req₂.slot (e a) = req₁.slot a)
    (hord : ∀ a, req₂.order (e a) = req₁.order a)
    (hrow : ∀ a j, req₂.row (e a) j = req₁.row a j) :
    (req₁.Indep ↔ req₂.Indep) ∧
    totalOrder req₂ = totalOrder req₁ ∧
    (∀ (hInd₁ : req₁.Indep) (hInd₂ : req₂.Indep) (d : Fin r → ℝ),
      localColength req₂ hInd₂ d = localColength req₁ hInd₁ d) := by
  have hind_iff : req₁.Indep ↔ req₂.Indep := by
    constructor
    · intro h1 b hb
      have ha : 0 < req₁.order (e.symm b) := by
        have := hord (e.symm b); rw [Equiv.apply_symm_apply] at this; omega
      obtain ⟨w, hw1, hw2⟩ := h1 (e.symm b) ha
      refine ⟨w, ?_, ?_⟩
      · have hs := hslot (e.symm b); rw [Equiv.apply_symm_apply] at hs
        have hr : ∀ j, req₂.row b j = req₁.row (e.symm b) j := fun j => by
          have := hrow (e.symm b) j; rwa [Equiv.apply_symm_apply] at this
        simp_rw [hs, hr]; exact hw1
      · intro b' hb' hsb hb'0
        have ha' : e.symm b' ≠ e.symm b := fun h => hb' (e.symm.injective h)
        have hsb' : req₁.slot (e.symm b') = req₁.slot (e.symm b) := by
          have h1s := hslot (e.symm b'); rw [Equiv.apply_symm_apply] at h1s
          have h2s := hslot (e.symm b); rw [Equiv.apply_symm_apply] at h2s
          rw [← h1s, ← h2s, hsb]
        have hb'0' : 0 < req₁.order (e.symm b') := by
          have := hord (e.symm b'); rw [Equiv.apply_symm_apply] at this; omega
        have hr : ∀ j, req₂.row b' j = req₁.row (e.symm b') j := fun j => by
          have := hrow (e.symm b') j; rwa [Equiv.apply_symm_apply] at this
        simp_rw [hr]; exact hw2 (e.symm b') ha' hsb' hb'0'
    · intro h2 a ha
      have hb : 0 < req₂.order (e a) := by rw [hord a]; exact ha
      obtain ⟨w, hw1, hw2⟩ := h2 (e a) hb
      refine ⟨w, ?_, ?_⟩
      · simp_rw [← hslot a, ← hrow a]; exact hw1
      · intro a' ha' hsa ha'0
        have hb' : e a' ≠ e a := fun h => ha' (e.injective h)
        have hsb' : req₂.slot (e a') = req₂.slot (e a) := by rw [hslot a', hslot a, hsa]
        have hb'0 : 0 < req₂.order (e a') := by rw [hord a']; exact ha'0
        simp_rw [← hrow a']; exact hw2 (e a') hb' hsb' hb'0
  have htot : totalOrder req₂ = totalOrder req₁ := by
    unfold totalOrder
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun a _ => hord a
  refine ⟨hind_iff, htot, fun hInd₁ hInd₂ d => ?_⟩
  have hval_eq : ∀ (z : Fin r → V0 p) (hz : ∀ j, z j ≠ 0),
      localColengthVal req₂ hInd₂ z hz = localColengthVal req₁ hInd₁ z hz := fun z hz => by
    -- Build `SCoef p K`-linear equivalence `LocalTarget req₁ ≃ₗ[S] LocalTarget req₂` intertwining `localVolMap`.
    have hid_b : ∀ b : β,
        Ideal.span {etaSlot (p := p) (K := K) (req₁.slot (e.symm b)) ^ req₁.order (e.symm b)} =
        Ideal.span {etaSlot (p := p) (K := K) (req₂.slot b) ^ req₂.order b} := fun b => by
      have hs := hslot (e.symm b); rw [Equiv.apply_symm_apply] at hs
      have ho := hord (e.symm b); rw [Equiv.apply_symm_apply] at ho
      rw [hs, ho]
    have hid_a : ∀ a : α,
        Ideal.span {etaSlot (p := p) (K := K) (req₁.slot a) ^ req₁.order a} =
        Ideal.span {etaSlot (p := p) (K := K) (req₂.slot (e a)) ^ req₂.order (e a)} := fun a => by
      rw [hslot a, hord a]
    let eT : LocalTarget (p := p) (K := K) req₁ ≃ₗ[SCoef p K] LocalTarget (p := p) (K := K) req₂ :=
      { toFun := fun x b => (Ideal.quotientEquivAlgOfEq (SCoef p K) (hid_b b)) (x (e.symm b))
        invFun := fun y a => (Ideal.quotientEquivAlgOfEq (SCoef p K) (hid_a a)).symm (y (e a))
        left_inv := fun x => funext fun a => by
          have h1 : ∀ (a' : α)
              (hI : Ideal.span {etaSlot (p := p) (K := K) (req₁.slot a') ^ req₁.order a'} =
                Ideal.span {etaSlot (p := p) (K := K) (req₂.slot (e a)) ^ req₂.order (e a)}),
              a' = a →
              (Ideal.quotientEquivAlgOfEq (SCoef p K) (hid_a a)).symm
                ((Ideal.quotientEquivAlgOfEq (SCoef p K) hI) (x a')) = x a := by
            intro a' hI ha'; subst ha'
            obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x a')
            rw [← hs]; rfl
          exact h1 (e.symm (e a)) (hid_b (e a)) (Equiv.symm_apply_apply e a)
        right_inv := fun y => funext fun b => by
          have h1 : ∀ (b' : β)
              (hI : Ideal.span {etaSlot (p := p) (K := K) (req₁.slot (e.symm b)) ^ req₁.order (e.symm b)} =
                Ideal.span {etaSlot (p := p) (K := K) (req₂.slot b') ^ req₂.order b'}),
              b' = b →
              (Ideal.quotientEquivAlgOfEq (SCoef p K) (hid_b b))
                ((Ideal.quotientEquivAlgOfEq (SCoef p K) hI).symm (y b')) = y b := by
            intro b' hI hb'; subst hb'
            obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (y b')
            rw [← hs]; rfl
          exact h1 (e (e.symm b)) (hid_a (e.symm b)) (Equiv.apply_symm_apply e b)
        map_add' := fun x₁ x₂ => funext fun b => map_add _ _ _
        map_smul' := fun s x => funext fun b => by
          dsimp only [Pi.smul_apply, RingHom.id_apply]
          exact map_smul (Ideal.quotientEquivAlgOfEq (SCoef p K) (hid_b b)).toLinearMap s (x (e.symm b)) }
    have hcomp : ∀ c : Fin r → SCoef p K,
        eT (localVolMap req₁ z c) = localVolMap req₂ z c := fun c => funext fun b => by
      have hsr : shiftedRowMap (req₁.row (e.symm b)) z c = shiftedRowMap (req₂.row b) z c := by
        unfold shiftedRowMap
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hr := hrow (e.symm b) j; rw [Equiv.apply_symm_apply] at hr; rw [hr]
      change (Ideal.quotientEquivAlgOfEq (SCoef p K) (hid_b b))
          (Ideal.Quotient.mk _ (shiftedRowMap (req₁.row (e.symm b)) z c)) =
        Ideal.Quotient.mk _ (shiftedRowMap (req₂.row b) z c)
      rw [hsr]
      rfl
    have hrange : Submodule.map eT.toLinearMap (LinearMap.range (localVolMap req₁ z)) =
        LinearMap.range (localVolMap req₂ z) := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, (hcomp c).symm⟩
      · rintro ⟨c, rfl⟩; exact ⟨localVolMap req₁ z c, ⟨c, rfl⟩, hcomp c⟩
    let eQ : (LocalTarget (p := p) (K := K) req₁ ⧸ LinearMap.range (localVolMap req₁ z)) ≃ₗ[SCoef p K]
        (LocalTarget (p := p) (K := K) req₂ ⧸ LinearMap.range (localVolMap req₂ z)) :=
      Submodule.Quotient.equiv _ _ eT hrange
    exact localColengthVal_eq_of_hasWittLen req₂ hInd₂ z hz
      ((localColengthVal_hasWittLen req₁ hInd₁ z hz).congr eQ)
  have hnn_eq : ∀ d' : Fin r → ℝ,
      localColengthNonneg req₂ hInd₂ d' = localColengthNonneg req₁ hInd₁ d' := fun d' => by
    unfold localColengthNonneg
    congr 1; ext w
    simp_rw [hval_eq]
  unfold localColength
  dsimp only
  rw [hnn_eq, htot]

/-- Rank-cast invariance of `localColength` across an equality `hr : r₁ = r₂`. -/
private lemma localColength_cast_rank
    {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {α β : Type*} [Fintype α] [Fintype β] {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (e : α ≃ β) (req₁ : LocalReq p K α r₁) (req₂ : LocalReq p K β r₂)
    (hslot : ∀ a, req₂.slot (e a) = req₁.slot a)
    (hord : ∀ a, req₂.order (e a) = req₁.order a)
    (hrow : ∀ a j, req₂.row (e a) (Fin.cast hr j) = req₁.row a j) :
    (req₁.Indep ↔ req₂.Indep) ∧
    totalOrder req₂ = totalOrder req₁ ∧
    (∀ (hInd₁ : req₁.Indep) (hInd₂ : req₂.Indep) (d₁ : Fin r₁ → ℝ) (d₂ : Fin r₂ → ℝ),
      (∀ j, d₂ (Fin.cast hr j) = d₁ j) →
      localColength req₂ hInd₂ d₂ = localColength req₁ hInd₁ d₁) := by
  subst hr
  obtain ⟨hi, ht, hl⟩ := localColength_reindex_equiv e req₁ req₂ hslot hord hrow
  exact ⟨hi, ht, fun hInd₁ hInd₂ d₁ d₂ hd => by
    have hd_eq : d₂ = d₁ := funext hd
    rw [hd_eq]; exact hl hInd₁ hInd₂ d₁⟩

/-- Determinant of a unit block-lower-triangular square matrix over any commutative ring `R` is `1`. -/
private lemma det_unit_blockLowerTriangular {α β R : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder β] [CommRing R] (blk : α → β) (W : Matrix α α R)
    (hupper : ∀ i j, blk i < blk j → W i j = 0)
    (hdiag : ∀ i j, blk i = blk j → W i j = if i = j then 1 else 0) :
    W.det = 1 := by
  have htri : W.BlockTriangular (OrderDual.toDual ∘ blk) := fun i j hij =>
    hupper i j hij
  rw [Matrix.BlockTriangular.det htri]
  refine Finset.prod_eq_one fun b _ => ?_
  have h1 : W.toSquareBlock (OrderDual.toDual ∘ blk) b = 1 := by
    apply Matrix.ext; intro i j
    change W i.1 j.1 = (1 : Matrix _ _ R) i j
    have hbi : blk i.1 = OrderDual.ofDual b := i.2
    have hbj : blk j.1 = OrderDual.ofDual b := j.2
    rw [hdiag i.1 j.1 (hbi.trans hbj.symm), Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hne]
  rw [h1, Matrix.det_one]

/-- Output natural-number order table on `Fin (2 * m + 1) ⊕ pf.pres.ιH` for piece `i` and `g`. -/
def qOutNat {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) :
    Fin (2 * pf.m + 1) ⊕ pf.pres.ιH → ℕ :=
  Sum.elim (fsp.qSymNat i) (fsp.qScNat i g)

/-- For every piece `i` and `g`, the packet order multiset `{qPktNat i g p}` equals the output
order multiset `{qOutNat i g y}`, yielding an exact order-preserving bijection `e_slot : ιP ≃ Fin (2m+1) ⊕ ιH`! -/
lemma exists_order_equiv_piece {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) :
    ∃ e : pf.pres.ιP ≃ (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH),
      ∀ p : pf.pres.ιP, qOutNat fsp i g (e p) = fsp.qPktNat i g p := by
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  let u_i := pieceMid fsp i
  have hu := pieceMid_mem fsp i
  -- For every `q : ℕ`, prove `|{p // qPktNat i g p = q}| = |{y // qOutNat i g y = q}|` using `pf.pres.hsum_test`.
  have hfib_card : ∀ q : ℕ,
      Fintype.card {p : pf.pres.ιP // fsp.qPktNat i g p = q} =
      Fintype.card {y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH // qOutNat fsp i g y = q} := by
    intro q
    let φ : ℝ → ℝ := fun x => if x = (q : ℝ) then 1 else 0
    have ht := pf.pres.hsum_test (eG g) u_i φ
    have hL : (∑ p : pf.pres.ιP, φ (pf.pres.q_pkt p (eG g) u_i)) =
        (Fintype.card {p : pf.pres.ιP // fsp.qPktNat i g p = q} : ℝ) := by
      rw [Fintype.card_subtype]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [fsp.hqPkt_on i g p u_i hu]
      dsimp only [φ]
      by_cases h : fsp.qPktNat i g p = q
      · rw [h, ite_eq_left rfl, ite_eq_left rfl, Nat.cast_one]
      · have hne : (fsp.qPktNat i g p : ℝ) ≠ (q : ℝ) := by exact_mod_cast h
        rw [ite_eq_right hne, ite_eq_right h, Nat.cast_zero]
    have hR : (∑ k_idx : Fin (2 * pf.m + 1),
          φ (symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u_i)) +
        (∑ h : pf.pres.ιH, φ (pf.pres.q_sc h (eG g) u_i)) =
        (Fintype.card {y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH // qOutNat fsp i g y = q} : ℝ) := by
      rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun k_idx _ => ?_
        rw [fsp.hqSym_on i g k_idx u_i hu]
        dsimp only [φ]
        by_cases h : fsp.qSymNat i k_idx = q
        · have h1 : qOutNat fsp i g (Sum.inl k_idx) = q := h
          have h2 : (fsp.qSymNat i k_idx : ℝ) = (q : ℝ) := by exact_mod_cast h
          rw [ite_eq_left h2, ite_eq_left h1, Nat.cast_one]
        · have h1 : qOutNat fsp i g (Sum.inl k_idx) ≠ q := h
          have h2 : (fsp.qSymNat i k_idx : ℝ) ≠ (q : ℝ) := by exact_mod_cast h
          rw [ite_eq_right h2, ite_eq_right h1, Nat.cast_zero]
      · refine Finset.sum_congr rfl fun h_idx _ => ?_
        rw [fsp.hqSc_on i g h_idx u_i hu]
        dsimp only [φ]
        by_cases h : fsp.qScNat i g h_idx = q
        · have h1 : qOutNat fsp i g (Sum.inr h_idx) = q := h
          have h2 : (fsp.qScNat i g h_idx : ℝ) = (q : ℝ) := by exact_mod_cast h
          rw [ite_eq_left h2, ite_eq_left h1, Nat.cast_one]
        · have h1 : qOutNat fsp i g (Sum.inr h_idx) ≠ q := h
          have h2 : (fsp.qScNat i g h_idx : ℝ) ≠ (q : ℝ) := by exact_mod_cast h
          rw [ite_eq_right h2, ite_eq_right h1, Nat.cast_zero]
    rw [hL, hR] at ht
    exact_mod_cast ht
  let eFib : ∀ q : ℕ, {p : pf.pres.ιP // fsp.qPktNat i g p = q} ≃
      {y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH // qOutNat fsp i g y = q} :=
    fun q => Fintype.equivOfCardEq (hfib_card q)
  let e : pf.pres.ιP ≃ (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :=
    (Equiv.sigmaFiberEquiv (fsp.qPktNat i g)).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv (qOutNat fsp i g)))
  refine ⟨e, fun p => ?_⟩
  change qOutNat fsp i g (eFib (fsp.qPktNat i g p) ⟨p, rfl⟩).1 = fsp.qPktNat i g p
  exact (eFib (fsp.qPktNat i g p) ⟨p, rfl⟩).2

/-- Chosen order-preserving bijection `slotOutEquiv fsp i g : pf.pres.ιP ≃ Fin (2m+1) ⊕ ιH` at `(i, g)`. -/
def slotOutEquiv {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) :
    pf.pres.ιP ≃ (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :=
  (exists_order_equiv_piece fsp i g).choose

lemma slotOutEquiv_order {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) (p : pf.pres.ιP) :
    qOutNat fsp i g (slotOutEquiv fsp i g p) = fsp.qPktNat i g p :=
  (exists_order_equiv_piece fsp i g).choose_spec p

/-- Fixed fallback bijection `slotOutEquivNone pf : pf.pres.ιP ≃ Fin (2m+1) ⊕ ιH` for `pieceAt m s = none`. -/
def slotOutEquivNone (pf : PresentedFrame spec) :
    pf.pres.ιP ≃ (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact pf.pres.hcard_eq)

/-- Combined slot-output bijection for `Option (Fin fsp.N_part)`. -/
def slotOutEquivOpt {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) :
    pf.pres.ιP ≃ (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :=
  match o with
  | some i => slotOutEquiv fsp i g
  | none => slotOutEquivNone pf

/-- Unimodular block-diagonal target leading matrix
`L_target pf g = diag(symPowMat (2 * m) ((markMatEM).map g⁻¹), 1_{ιH})`. -/
def L_target (pf : PresentedFrame spec) (g : Gal(EM spec.base pf.M / ℚ)) :
    Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (EM spec.base pf.M) :=
  Matrix.fromBlocks (symPowMat (2 * pf.m) ((markMatEM spec pf.M).map g⁻¹.toRingHom)) 0 0 1

lemma L_target_det (pf : PresentedFrame spec) (g : Gal(EM spec.base pf.M / ℚ)) :
    (L_target pf g).det = 1 := by
  unfold L_target
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hdet : ((markMatEM spec pf.M).map g⁻¹.toRingHom).det = 1 := by
    change (g⁻¹.toRingHom.mapMatrix (markMatEM spec pf.M)).det = 1
    rw [← RingHom.map_det, markMatEM_det, map_one]
  rw [symPowMat_det (2 * pf.m) _, hdet, one_pow]

lemma L_target_mul_inv (pf : PresentedFrame spec) (g : Gal(EM spec.base pf.M / ℚ)) :
    L_target pf g *
      Matrix.fromBlocks (symPowMat (2 * pf.m) (((markMatEM spec pf.M).map g⁻¹.toRingHom)⁻¹)) 0 0 1 = 1 := by
  unfold L_target
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
  rw [← symPowMat_mul]
  have hdet : IsUnit ((markMatEM spec pf.M).map g⁻¹.toRingHom).det := by
    change IsUnit (g⁻¹.toRingHom.mapMatrix (markMatEM spec pf.M)).det
    rw [← RingHom.map_det, markMatEM_det, map_one]; exact isUnit_one
  rw [Matrix.mul_nonsing_inv _ hdet, symPowMat_one, Matrix.fromBlocks_one]

/-- Helper lifting an active output index `y : Fin (2m+1) ⊕ ιH` (`q ≤ qOutNat fsp i g y`)
into the active output sum type `outSym ⊕ outRes` of `pf.mfr.levelTri`. -/
private def liftOutAct {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) (q : ℕ) :
    (y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) → q ≤ qOutNat fsp i g y →
    {k_idx : Fin (2 * pf.m + 1) // (q : ℝ) ≤
      symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx
        (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) (pieceMid fsp i)} ⊕
    {h : pf.pres.ιH // (q : ℝ) ≤
      pf.pres.q_sc h (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) (pieceMid fsp i)}
  | Sum.inl k_idx, hy => Sum.inl ⟨k_idx, by
      rw [fsp.hqSym_on i g k_idx (pieceMid fsp i) (pieceMid_mem fsp i)]
      exact_mod_cast hy⟩
  | Sum.inr h_idx, hy => Sum.inr ⟨h_idx, by
      rw [fsp.hqSc_on i g h_idx (pieceMid fsp i) (pieceMid_mem fsp i)]
      exact_mod_cast hy⟩

/-- Filtration-preserving piece row-change matrix `R_piece fsp i g : Matrix ιP ιP E` assembled
from `pf.mfr.levelTri` on active rows (`qPktNat ≥ 1`) and `L_target * pf.mfr.M_inv` on zero-order rows. -/
def R_piece {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) :
    Matrix pf.pres.ιP pf.pres.ιP (EM spec.base pf.M) :=
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  let u_i := pieceMid fsp i
  Matrix.of fun x y =>
    let q_x := fsp.qPktNat i g x
    let out_x := slotOutEquiv fsp i g x
    if hq : 1 ≤ q_x then
      let hTri := pf.mfr.levelTri (eG g) u_i (q_x : ℝ) (Nat.cast_pos.mpr (by omega))
      let T := hTri.choose_spec.choose
      if hy : (q_x : ℝ) ≤ pf.pres.q_pkt y (eG g) u_i then
        T (liftOutAct fsp i g q_x out_x (slotOutEquiv_order fsp i g x).ge) ⟨y, hy⟩
      else 0
    else
      (L_target pf g * pf.mfr.M_inv) out_x y

/-- Fallback row-change matrix `R_none pf g` for slots where `pieceAt m s = none` (all orders `0`),
mapping `pf.mfr.M` directly to `L_target pf g` (reindexed by `slotOutEquivNone`). -/
def R_none (pf : PresentedFrame spec) (g : Gal(EM spec.base pf.M / ℚ)) :
    Matrix pf.pres.ιP pf.pres.ιP (EM spec.base pf.M) :=
  Matrix.of fun x y => (L_target pf g * pf.mfr.M_inv) (slotOutEquivNone pf x) y

/-- Combined row-change matrix for `o : Option (Fin fsp.N_part)`. -/
def R_opt {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) :
    Matrix pf.pres.ιP pf.pres.ιP (EM spec.base pf.M) :=
  match o with
  | some i => R_piece fsp i g
  | none => R_none pf g

lemma R_piece_filt {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP)
    (hne : R_piece fsp i g x y ≠ 0) :
    fsp.qPktNat i g x ≤ fsp.qPktNat i g y := by
  by_cases hq : 1 ≤ fsp.qPktNat i g x
  · by_contra hlt
    push Not at hlt
    apply hne
    unfold R_piece
    simp only [Matrix.of_apply, dite_eq_left hq]
    have hnot : ¬ ((fsp.qPktNat i g x : ℝ) ≤ pf.pres.q_pkt y
        (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) (pieceMid fsp i)) := by
      rw [fsp.hqPkt_on i g y (pieceMid fsp i) (pieceMid_mem fsp i)]
      exact_mod_cast not_le.mpr hlt
    exact dite_eq_right hnot
  · omega

lemma R_none_mul_M (pf : PresentedFrame spec) (g : Gal(EM spec.base pf.M / ℚ))
    (x : pf.pres.ιP) (col : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :
    (R_none pf g * pf.mfr.M) x col = L_target pf g (slotOutEquivNone pf x) col := by
  have h1 : (R_none pf g * pf.mfr.M) x col =
      ((L_target pf g * pf.mfr.M_inv) * pf.mfr.M) (slotOutEquivNone pf x) col := by
    simp only [Matrix.mul_apply, R_none, Matrix.of_apply]
  rw [h1, Matrix.mul_assoc, pf.mfr.h_inv_mul, Matrix.mul_one]

/-- Block-triangularization and exact diagonal-block leading rows of `R_piece fsp i g * pf.mfr.M`
for ALL rows `x : pf.pres.ιP` (both active `qPktNat ≥ 1` and zero-order `qPktNat = 0`)! -/
lemma R_piece_mul_M_props {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) (x : pf.pres.ιP)
    (col : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :
    (blockOfCoord pf.mfr.blockEquiv (slotOutEquiv fsp i g x) <
        blockOfCoord pf.mfr.blockEquiv col →
      (R_piece fsp i g * pf.mfr.M) x col = 0) ∧
    (blockOfCoord pf.mfr.blockEquiv (slotOutEquiv fsp i g x) =
        blockOfCoord pf.mfr.blockEquiv col →
      (R_piece fsp i g * pf.mfr.M) x col = L_target pf g (slotOutEquiv fsp i g x) col) := by
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  let u_i := pieceMid fsp i
  have hu := pieceMid_mem fsp i
  by_cases hq : 1 ≤ fsp.qPktNat i g x
  · -- Active row `q_x ≥ 1`: comes directly from `pf.mfr.levelTri (eG g) u_i q_x`!
    let q_x := fsp.qPktNat i g x
    have hTri := pf.mfr.levelTri (eG g) u_i (q_x : ℝ) (Nat.cast_pos.mpr (by omega))
    let T := hTri.choose_spec.choose
    have hT_spec := hTri.choose_spec.choose_spec.choose_spec
    have hup := hT_spec.2.2.2.1
    have hdiag := hT_spec.2.2.2.2
    let inAct := {p : pf.pres.ιP // (q_x : ℝ) ≤ pf.pres.q_pkt p (eG g) u_i}
    let outSym := {k_idx : Fin (2 * pf.m + 1) // (q_x : ℝ) ≤
      symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u_i}
    let outRes := {h : pf.pres.ιH // (q_x : ℝ) ≤ pf.pres.q_sc h (eG g) u_i}
    let E_in : Matrix inAct pf.pres.ιP (EM spec.base pf.M) := MetricFlag.stdRows (Subtype.val : inAct → pf.pres.ιP)
    let j_x : outSym ⊕ outRes :=
      liftOutAct fsp i g q_x (slotOutEquiv fsp i g x) (slotOutEquiv_order fsp i g x).ge
    have hrow_eq : (R_piece fsp i g * pf.mfr.M) x col = (T * (E_in * pf.mfr.M)) j_x col := by
      have hEM : ∀ y : inAct, (E_in * pf.mfr.M) y col = pf.mfr.M y.1 col := fun y => by
        rw [Matrix.mul_apply, Finset.sum_eq_single y.1]
        · simp [E_in, MetricFlag.stdRows]
        · intro z _ hz; simp [E_in, MetricFlag.stdRows, hz.symm]
        · intro h; exact absurd (Finset.mem_univ y.1) h
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp_rw [hEM]
      have hent : ∀ y : pf.pres.ιP,
          R_piece fsp i g x y * pf.mfr.M y col =
            if hy : (q_x : ℝ) ≤ pf.pres.q_pkt y (eG g) u_i then
              T j_x ⟨y, hy⟩ * pf.mfr.M y col
            else 0 := fun y => by
        unfold R_piece
        simp only [Matrix.of_apply, dite_eq_left hq]
        by_cases hy : (q_x : ℝ) ≤ pf.pres.q_pkt y (eG g) u_i
        · rw [dite_eq_left hy, dite_eq_left hy]
        · rw [dite_eq_right hy, dite_eq_right hy, zero_mul]
      simp_rw [hent]
      exact sum_dite_zero_eq_subtype (fun y : pf.pres.ιP => (q_x : ℝ) ≤ pf.pres.q_pkt y (eG g) u_i)
        (fun y => T j_x y * pf.mfr.M y.1 col)
    have hj_blk : Sum.elim (fun _ : outSym => pf.mfr.blockEquiv.symm none)
          (fun h : outRes => pf.mfr.blockEquiv.symm (some h.1)) j_x =
        blockOfCoord pf.mfr.blockEquiv (slotOutEquiv fsp i g x) := by
      dsimp only [j_x]
      have hblk_gen : ∀ (y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (hy : q_x ≤ qOutNat fsp i g y),
          Sum.elim (fun _ : outSym => pf.mfr.blockEquiv.symm none)
            (fun h : outRes => pf.mfr.blockEquiv.symm (some h.1)) (liftOutAct fsp i g q_x y hy) =
          blockOfCoord pf.mfr.blockEquiv y := fun y hy => by
        cases y <;> rfl
      exact hblk_gen _ _
    rw [hrow_eq]
    constructor
    · intro hlt
      exact hup j_x col (by rw [hj_blk]; exact hlt)
    · intro heq
      rw [hdiag j_x col (by rw [hj_blk]; exact heq)]
      have hdiag_gen : ∀ (y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (hy : q_x ≤ qOutNat fsp i g y),
          y = slotOutEquiv fsp i g x →
          (Matrix.fromBlocks
            (if hi : ∃ c₀, FilteredExchange.Inside pf.q.core u_i c₀ then
              Matrix.of fun (k_idx : outSym) (col_k : Fin (2 * pf.m + 1)) =>
                symPowMat (2 * pf.m) (pf.P_cls (pf.c.cls (eG g, hi.choose))) k_idx.1 col_k
            else 0) 0 0 (MetricFlag.stdRows (Subtype.val : outRes → pf.pres.ιH)))
            (liftOutAct fsp i g q_x y hy) col = L_target pf g y col := by
        intro y hy hy_eq
        cases y with
        | inl k_idx =>
          cases col with
          | inl col_k =>
            obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin pf.q.N, fsp.coreOf i = some c₀ := by
              cases hco : fsp.coreOf i with
              | some c₀ => exact ⟨c₀, rfl⟩
              | none =>
                exfalso
                have ht0 : fsp.tNat i = 0 := by rw [fsp.htNat_core, hco]; rfl
                have ha0 : fsp.aNat i = 0 := by rw [fsp.haNat_core, hco]; rfl
                have hq0 : q_x = 0 := by
                  have h1 : q_x ≤ 0 := by simpa [qOutNat, fsp.hqSym_eq, ht0, ha0] using hy
                  omega
                omega
            have hins : ∃ c₁ : Fin pf.q.N, FilteredExchange.Inside pf.q.core u_i c₁ :=
              ⟨c₀, pieceMid_inside_core fsp hc₀⟩
            simp only [liftOutAct, Matrix.fromBlocks_apply₁₁, dite_eq_left hins, Matrix.of_apply, L_target]
            rw [pf.hP_cls_eq]
            simp only [eG, MulEquiv.symm_apply_apply]
          | inr col_h =>
            rw [← hy_eq] at heq
            simp only [blockOfCoord, Sum.elim_inl, Sum.elim_inr] at heq
            have hcontra := pf.mfr.blockEquiv.symm.injective heq
            cases hcontra
        | inr h_idx =>
          cases col with
          | inl col_k =>
            rw [← hy_eq] at heq
            simp only [blockOfCoord, Sum.elim_inl, Sum.elim_inr] at heq
            have hcontra := pf.mfr.blockEquiv.symm.injective heq
            cases hcontra
          | inr col_h =>
            simp only [liftOutAct, Matrix.fromBlocks_apply₂₂, MetricFlag.stdRows, Matrix.of_apply,
              L_target, Matrix.one_apply]
      exact hdiag_gen (slotOutEquiv fsp i g x) (slotOutEquiv_order fsp i g x).ge rfl
  · -- Zero-order row `q_x = 0`: row `x` of `R_piece` is `(L_target * M_inv) (slotOutEquiv x)`!
    have hrow_eq : (R_piece fsp i g * pf.mfr.M) x col =
        L_target pf g (slotOutEquiv fsp i g x) col := by
      have h1 : (R_piece fsp i g * pf.mfr.M) x col =
          ((L_target pf g * pf.mfr.M_inv) * pf.mfr.M) (slotOutEquiv fsp i g x) col := by
        simp only [Matrix.mul_apply, R_piece, Matrix.of_apply, dite_eq_right hq]
      rw [h1, Matrix.mul_assoc, pf.mfr.h_inv_mul, Matrix.mul_one]
    rw [hrow_eq]
    constructor
    · intro hlt
      cases hx : slotOutEquiv fsp i g x with
      | inl kx =>
        cases col with
        | inl kc => rw [hx] at hlt; simp [blockOfCoord] at hlt
        | inr hc => simp [L_target]
      | inr hx' =>
        cases col with
        | inl kc => simp [L_target]
        | inr hc =>
          rw [hx] at hlt
          have hne : hx' ≠ hc := fun h => by subst h; simp [blockOfCoord] at hlt
          simp [L_target, Matrix.one_apply_ne hne]
    · intro _; rfl

/-- Exact level determinant of `R_piece fsp i g`: for EVERY level `l ≥ 1`, restricting `R_piece fsp i g`
to `{x // l ≤ fsp.qPktNat i g x}` has determinant `± pf.mfr.detAt (eG g) (pieceMid fsp i) (l : ℝ)`! -/
lemma R_piece_level_det {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) (l : ℕ) (hl : 1 ≤ l) :
    let S_l := {x : pf.pres.ιP // l ≤ fsp.qPktNat i g x}
    let R_l : Matrix S_l S_l (EM spec.base pf.M) := fun x y => R_piece fsp i g x.1 y.1
    R_l.det = pf.mfr.detAt (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) (pieceMid fsp i) (l : ℝ) ∨
    R_l.det = -(pf.mfr.detAt (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) (pieceMid fsp i) (l : ℝ)) := by
  intro S_l R_l
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  let u_i := pieceMid fsp i
  have hu := pieceMid_mem fsp i
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨eTri, T, T_inv, hTT, hTT', hdetT, hupT, hdiagT⟩ := pf.mfr.levelTri (eG g) u_i (l : ℝ) hl_pos
  let inAct := {p : pf.pres.ιP // (l : ℝ) ≤ pf.pres.q_pkt p (eG g) u_i}
  let outSym := {k_idx : Fin (2 * pf.m + 1) // (l : ℝ) ≤
    symTargetProfile pf.F_data pf.q.core pf.q.trace pf.q.orders pf.m k_idx (eG g) u_i}
  let outRes := {h : pf.pres.ιH // (l : ℝ) ≤ pf.pres.q_sc h (eG g) u_i}
  let outAct := outSym ⊕ outRes
  let outBlk : outAct → Fin (frameNumBlocks pf) :=
    Sum.elim (fun _ => pf.mfr.blockEquiv.symm none) (fun h => pf.mfr.blockEquiv.symm (some h.1))
  let E_in : Matrix inAct pf.pres.ιP (EM spec.base pf.M) := MetricFlag.stdRows (Subtype.val : inAct → pf.pres.ιP)
  let leadMono : Matrix outSym (Fin (2 * pf.m + 1)) (EM spec.base pf.M) :=
    if hi : ∃ c₀, FilteredExchange.Inside pf.q.core u_i c₀ then
      Matrix.of fun k_idx col => symPowMat (2 * pf.m) (pf.P_cls (pf.c.cls (eG g, hi.choose))) k_idx.1 col
    else 0
  let E_out : Matrix outAct (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (EM spec.base pf.M) :=
    Matrix.fromBlocks leadMono 0 0 (MetricFlag.stdRows (Subtype.val : outRes → pf.pres.ιH))
  -- Equivalence `e_in : S_l ≃ inAct` (identity on `.val`) and `e_out : S_l ≃ outAct` (via `slotOutEquiv`).
  let e_in : S_l ≃ inAct :=
    Equiv.subtypeEquivRight fun p => by
      rw [fsp.hqPkt_on i g p u_i hu]; exact Nat.cast_le.symm
  let e_out_inv : outAct → S_l := fun j =>
    match j with
    | Sum.inl k_idx => ⟨(slotOutEquiv fsp i g).symm (Sum.inl k_idx.1), by
        have h1 := k_idx.2
        rw [fsp.hqSym_on i g k_idx.1 u_i hu] at h1
        have ho := slotOutEquiv_order fsp i g ((slotOutEquiv fsp i g).symm (Sum.inl k_idx.1))
        rw [Equiv.apply_symm_apply] at ho
        have h2 : l ≤ fsp.qSymNat i k_idx.1 := by exact_mod_cast h1
        exact h2.trans_eq ho⟩
    | Sum.inr h_idx => ⟨(slotOutEquiv fsp i g).symm (Sum.inr h_idx.1), by
        have h1 := h_idx.2
        rw [fsp.hqSc_on i g h_idx.1 u_i hu] at h1
        have ho := slotOutEquiv_order fsp i g ((slotOutEquiv fsp i g).symm (Sum.inr h_idx.1))
        rw [Equiv.apply_symm_apply] at ho
        have h2 : l ≤ fsp.qScNat i g h_idx.1 := by exact_mod_cast h1
        exact h2.trans_eq ho⟩
  let e_out : S_l ≃ outAct :=
    { toFun := fun x =>
        liftOutAct fsp i g l (slotOutEquiv fsp i g x.1) ((slotOutEquiv_order fsp i g x.1).symm ▸ x.2)
      invFun := e_out_inv
      left_inv := fun x => Subtype.ext (by
        have h1 : ∀ (y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (hy : l ≤ qOutNat fsp i g y),
            (e_out_inv (liftOutAct fsp i g l y hy)).1 = (slotOutEquiv fsp i g).symm y := fun y hy => by
          cases y <;> rfl
        exact (h1 _ _).trans (Equiv.symm_apply_apply _ _))
      right_inv := fun j => by
        cases j with
        | inl k_idx =>
          dsimp only
          have hright : ∀ (y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (hy : l ≤ qOutNat fsp i g y),
              y = Sum.inl k_idx.1 → liftOutAct fsp i g l y hy = Sum.inl k_idx := by
            intro y hy hyeq; subst hyeq; rfl
          exact hright _ _ (Equiv.apply_symm_apply _ _)
        | inr h_idx =>
          dsimp only
          have hright : ∀ (y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (hy : l ≤ qOutNat fsp i g y),
              y = Sum.inr h_idx.1 → liftOutAct fsp i g l y hy = Sum.inr h_idx := by
            intro y hy hyeq; subst hyeq; rfl
          exact hright _ _ (Equiv.apply_symm_apply _ _) }
  -- Form `W = (R_l.submatrix e_out.symm e_in.symm) * T_inv : Matrix outAct outAct E`.
  let R_re : Matrix outAct inAct (EM spec.base pf.M) := R_l.submatrix e_out.symm e_in.symm
  let W : Matrix outAct outAct (EM spec.base pf.M) := R_re * T_inv
  have hWA : W * (T * (E_in * pf.mfr.M)) = R_re * (E_in * pf.mfr.M) := by
    dsimp only [W]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T_inv T, hTT', Matrix.one_mul]
  -- Evaluate `(R_re * (E_in * pf.mfr.M)) j col = (R_piece * pf.mfr.M) (e_out.symm j).1 col`!
  have hRM : ∀ (j : outAct) (col : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH),
      (R_re * (E_in * pf.mfr.M)) j col = (R_piece fsp i g * pf.mfr.M) (e_out.symm j).1 col := by
    intro j col
    have hEM : ∀ y : inAct, (E_in * pf.mfr.M) y col = pf.mfr.M y.1 col := fun y => by
      rw [Matrix.mul_apply, Finset.sum_eq_single y.1]
      · simp [E_in, MetricFlag.stdRows]
      · intro z _ hz; simp [E_in, MetricFlag.stdRows, hz.symm]
      · intro h; exact absurd (Finset.mem_univ y.1) h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [hEM]
    rw [← Equiv.sum_comp e_in]
    have hle_sub : ∀ y : pf.pres.ιP, R_piece fsp i g (e_out.symm j).1 y ≠ 0 → l ≤ fsp.qPktNat i g y := by
      intro y hne
      exact (e_out.symm j).2.trans (R_piece_filt fsp i g (e_out.symm j).1 y hne)
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y : pf.pres.ιP => l ≤ fsp.qPktNat i g y))
      (fun y _ hy => by
        have hnot : ¬ (l ≤ fsp.qPktNat i g y) := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h0 : R_piece fsp i g (e_out.symm j).1 y = 0 := by
          by_contra hne; exact hnot (hle_sub y hne)
        rw [h0, zero_mul])]
    refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun _ _ => rfl)
  -- Check that `R_re * (E_in * M)` has the EXACT same upper-0 and diagonal-`E_out` blocks as `T * (E_in * M)`!
  have hout_val : ∀ j : outAct, slotOutEquiv fsp i g (e_out.symm j).1 =
      Sum.map Subtype.val Subtype.val j := fun j => by
    cases j with
    | inl k_idx => simp [e_out, e_out_inv]
    | inr h_idx => simp [e_out, e_out_inv]
  have hout_blk : ∀ j : outAct,
      blockOfCoord pf.mfr.blockEquiv (slotOutEquiv fsp i g (e_out.symm j).1) = outBlk j := fun j => by
    rw [hout_val j]; cases j <;> rfl
  have hR_up : ∀ (j : outAct) (col : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH),
      outBlk j < blockOfCoord pf.mfr.blockEquiv col → (R_re * (E_in * pf.mfr.M)) j col = 0 := by
    intro j col hlt
    rw [hRM j col]
    exact (R_piece_mul_M_props fsp i g (e_out.symm j).1 col).1 (by rw [hout_blk j]; exact hlt)
  have hR_diag : ∀ (j : outAct) (col : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH),
      outBlk j = blockOfCoord pf.mfr.blockEquiv col → (R_re * (E_in * pf.mfr.M)) j col = E_out j col := by
    intro j col heq
    rw [hRM j col, (R_piece_mul_M_props fsp i g (e_out.symm j).1 col).2 (by rw [hout_blk j]; exact heq),
      hout_val j]
    cases j with
    | inl k_idx =>
      cases col with
      | inl col_k =>
        -- Since `1 ≤ l ≤ qSymNat i k_idx`, `fsp.coreOf i = some c₀`!
        obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin pf.q.N, fsp.coreOf i = some c₀ := by
          cases hco : fsp.coreOf i with
          | some c₀ => exact ⟨c₀, rfl⟩
          | none =>
            exfalso
            have ht0 : fsp.tNat i = 0 := by rw [fsp.htNat_core, hco]; rfl
            have ha0 : fsp.aNat i = 0 := by rw [fsp.haNat_core, hco]; rfl
            have h1 := k_idx.2
            rw [fsp.hqSym_on i g k_idx.1 u_i hu, fsp.hqSym_eq, ht0, ha0] at h1
            have : l ≤ 0 := by exact_mod_cast h1
            omega
        have hins : ∃ c₁ : Fin pf.q.N, FilteredExchange.Inside pf.q.core u_i c₁ := ⟨c₀, pieceMid_inside_core fsp hc₀⟩
        simp only [Sum.map_inl, L_target, E_out, leadMono, Matrix.fromBlocks_apply₁₁,
          dite_eq_left hins, Matrix.of_apply]
        rw [pf.hP_cls_eq]
        simp only [eG, MulEquiv.symm_apply_apply]
      | inr col_h =>
        simp only [outBlk, Sum.elim_inl, blockOfCoord, Sum.elim_inr] at heq
        exact absurd (pf.mfr.blockEquiv.symm.injective heq) (by simp)
    | inr h_idx =>
      cases col with
      | inl col_k =>
        simp only [outBlk, Sum.elim_inr, blockOfCoord, Sum.elim_inl] at heq
        exact absurd (pf.mfr.blockEquiv.symm.injective heq) (by simp)
      | inr col_h =>
        simp only [Sum.map_inr, L_target, E_out, MetricFlag.stdRows, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.one_apply]
  -- Linear independence of rows of `E_out` inside each block `h : Fin B` on columns of block `h`!
  have hli_blk : ∀ (h : Fin (frameNumBlocks pf)) (c : {j : outAct // outBlk j = h} → EM spec.base pf.M),
      (∀ col : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH, blockOfCoord pf.mfr.blockEquiv col = h →
        ∑ j : {j : outAct // outBlk j = h}, c j * E_out j.1 col = 0) →
      ∀ j, c j = 0 := by
    intro h c hc
    cases hb : pf.mfr.blockEquiv h with
    | none =>
      have hblk : h = pf.mfr.blockEquiv.symm none := (Equiv.eq_symm_apply _).mpr hb
      -- Every `j` with `outBlk j = h` is `Sum.inl k_idx`, and `leadMono` rows are a subset of rows of `symPowMat` (`det = 1`)!
      intro j
      cases hj_eq : j.1 with
      | inr h_idx =>
        have h2 := j.2; rw [hj_eq, hblk] at h2
        exact absurd (pf.mfr.blockEquiv.symm.injective h2) (by simp)
      | inl k_idx =>
        -- Since `outSym` is nonempty (contains `k_idx`), `fsp.coreOf i = some c₀`!
        obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin pf.q.N, fsp.coreOf i = some c₀ := by
          cases hco : fsp.coreOf i with
          | some c₀ => exact ⟨c₀, rfl⟩
          | none =>
            exfalso
            have ht0 : fsp.tNat i = 0 := by rw [fsp.htNat_core, hco]; rfl
            have ha0 : fsp.aNat i = 0 := by rw [fsp.haNat_core, hco]; rfl
            have h1 := k_idx.2
            rw [fsp.hqSym_on i g k_idx.1 u_i hu, fsp.hqSym_eq, ht0, ha0] at h1
            have : l ≤ 0 := by exact_mod_cast h1
            omega
        have hins : ∃ c₁ : Fin pf.q.N, FilteredExchange.Inside pf.q.core u_i c₁ := ⟨c₀, pieceMid_inside_core fsp hc₀⟩
        have hP_det : (pf.P_cls (pf.c.cls (eG g, hins.choose))).det = 1 := by
          rw [pf.hP_cls_eq]
          change (((eG.symm (eG g))⁻¹.toRingHom).mapMatrix (markMatEM spec pf.M)).det = 1
          rw [← RingHom.map_det, markMatEM_det, map_one]
        have hli_all : LinearIndependent (EM spec.base pf.M)
            (symPowMat (2 * pf.m) (pf.P_cls (pf.c.cls (eG g, hins.choose)))).row :=
          Matrix.linearIndependent_rows_of_det_ne_zero
            (A := symPowMat (2 * pf.m) (pf.P_cls (pf.c.cls (eG g, hins.choose))))
            (by rw [symPowMat_det (2 * pf.m) _, hP_det, one_pow]; exact one_ne_zero)
        let f_inj : {j : outAct // outBlk j = h} → Fin (2 * pf.m + 1) := fun j' =>
          match j'.1 with
          | Sum.inl k' => k'.1
          | Sum.inr _ => 0
        have hf_inj : Function.Injective f_inj := fun a b hab => by
          apply Subtype.ext
          cases ha : a.1 with
          | inr ha' =>
            have h2 := a.2; rw [ha, hblk] at h2
            exact absurd (pf.mfr.blockEquiv.symm.injective h2) (by simp)
          | inl ka =>
            cases hb' : b.1 with
            | inr hb'' =>
              have h2 := b.2; rw [hb', hblk] at h2
              exact absurd (pf.mfr.blockEquiv.symm.injective h2) (by simp)
            | inl kb =>
              dsimp only [f_inj] at hab; rw [ha, hb'] at hab
              exact congrArg Sum.inl (Subtype.ext hab)
        have hli_sub := hli_all.comp f_inj hf_inj
        rw [Fintype.linearIndependent_iff] at hli_sub
        refine hli_sub c ?_ j
        funext col_k
        have hcol := hc (Sum.inl col_k) (by simp [blockOfCoord, hblk])
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
          Matrix.row_apply, Pi.zero_apply]
        rw [← hcol]
        refine Finset.sum_congr rfl fun j' _ => ?_
        cases hj' : j'.1 with
        | inr h' =>
          have h2 := j'.2; rw [hj', hblk] at h2
          exact absurd (pf.mfr.blockEquiv.symm.injective h2) (by simp)
        | inl k' =>
          dsimp only [f_inj, E_out, leadMono]
          rw [hj']
          simp [dite_eq_left hins]
    | some h₀ =>
      have hblk : h = pf.mfr.blockEquiv.symm (some h₀) := (Equiv.eq_symm_apply _).mpr hb
      intro j
      have hcol := hc (Sum.inr h₀) (by simp [blockOfCoord, hblk])
      have huniq : ∀ j' : {j : outAct // outBlk j = h}, j' = j := fun j' => by
        apply Subtype.ext
        cases hj1 : j'.1 with
        | inl k' =>
          have h2 := j'.2; rw [hj1, hblk] at h2
          exact absurd (pf.mfr.blockEquiv.symm.injective h2) (by simp)
        | inr h1 =>
          cases hj2 : j.1 with
          | inl k' =>
            have h2 := j.2; rw [hj2, hblk] at h2
            exact absurd (pf.mfr.blockEquiv.symm.injective h2) (by simp)
          | inr h2' =>
            have h1_eq : pf.mfr.blockEquiv.symm (some h1.1) = pf.mfr.blockEquiv.symm (some h₀) := by
              have ht := j'.2; rw [hj1, hblk] at ht; exact ht
            have h2_eq : pf.mfr.blockEquiv.symm (some h2'.1) = pf.mfr.blockEquiv.symm (some h₀) := by
              have ht := j.2; rw [hj2, hblk] at ht; exact ht
            have e1 : h1.1 = h₀ := Option.some.inj (pf.mfr.blockEquiv.symm.injective h1_eq)
            have e2 : h2'.1 = h₀ := Option.some.inj (pf.mfr.blockEquiv.symm.injective h2_eq)
            exact congrArg Sum.inr (Subtype.ext (e1.trans e2.symm))
      rw [Finset.sum_eq_single j (fun j' _ hne => absurd (huniq j') hne)
        (fun h => absurd (Finset.mem_univ j) h)] at hcol
      cases hj2 : j.1 with
      | inl k' =>
        have h2 := j.2; rw [hj2, hblk] at h2
        exact absurd (pf.mfr.blockEquiv.symm.injective h2) (by simp)
      | inr h2' =>
        have h2_eq : pf.mfr.blockEquiv.symm (some h2'.1) = pf.mfr.blockEquiv.symm (some h₀) := by
          have ht := j.2; rw [hj2, hblk] at ht; exact ht
        have e2 : h2'.1 = h₀ := Option.some.inj (pf.mfr.blockEquiv.symm.injective h2_eq)
        rw [hj2] at hcol
        simp only [E_out, MetricFlag.stdRows, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, e2, ↓reduceIte, mul_one] at hcol
        exact hcol
  -- By downward induction on block `h' : Fin B`, prove `W` is unit block-lower-triangular!
  have hW_upper : ∀ j j' : outAct, outBlk j < outBlk j' → W j j' = 0 := by
    intro j
    -- Strong downward induction on `d = frameNumBlocks pf - 1 - (outBlk j').val`!
    suffices hdown : ∀ (d : ℕ) (j' : outAct),
        frameNumBlocks pf - 1 - (outBlk j').val ≤ d → outBlk j < outBlk j' → W j j' = 0 by
      intro j' hlt
      exact hdown (frameNumBlocks pf) j' (by omega) hlt
    intro d
    induction d with
    | zero =>
      intro j' hd hlt
      let h' := outBlk j'
      have hmax : ∀ j'' : outAct, ¬ (h' < outBlk j'') := fun j'' hgt => by
        have := (outBlk j'').isLt; omega
      refine hli_blk h' (fun x => W j x.1) (fun col hcol => ?_) ⟨j', rfl⟩
      have h0 : (W * (T * (E_in * pf.mfr.M))) j col = 0 := by
        rw [hWA]; exact hR_up j col (by rw [hcol]; exact hlt)
      rw [Matrix.mul_apply] at h0
      rw [← h0]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j'' : outAct => outBlk j'' = h'))
        (fun j'' _ hnot => by
          have hne : outBlk j'' ≠ h' := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hlt'' : outBlk j'' < h' := lt_of_le_of_ne (not_lt.mp (hmax j'')) hne
          rw [hupT j'' col (by change outBlk j'' < blockOfCoord pf.mfr.blockEquiv col; rw [hcol]; exact hlt''), mul_zero])]
      refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun y hy => ?_)
      rw [hdiagT y col (by change outBlk y = blockOfCoord pf.mfr.blockEquiv col; rw [(Finset.mem_filter.mp hy).2, hcol])]
    | succ d ih =>
      intro j' hd hlt
      let h' := outBlk j'
      refine hli_blk h' (fun x => W j x.1) (fun col hcol => ?_) ⟨j', rfl⟩
      have h0 : (W * (T * (E_in * pf.mfr.M))) j col = 0 := by
        rw [hWA]; exact hR_up j col (by rw [hcol]; exact hlt)
      rw [Matrix.mul_apply] at h0
      rw [← h0]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j'' : outAct => outBlk j'' = h'))
        (fun j'' _ hnot => by
          have hne : outBlk j'' ≠ h' := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rcases lt_or_gt_of_ne hne with hlt'' | hgt''
          · rw [hupT j'' col (by change outBlk j'' < blockOfCoord pf.mfr.blockEquiv col; rw [hcol]; exact hlt''), mul_zero]
          · have h_ind : frameNumBlocks pf - 1 - (outBlk j'').val ≤ d := by
              have h1 : h'.val < (outBlk j'').val := hgt''
              have h2 : (outBlk j'').val < frameNumBlocks pf := (outBlk j'').isLt
              omega
            rw [ih j'' h_ind (hlt.trans hgt''), zero_mul])]
      refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun y hy => ?_)
      rw [hdiagT y col (by change outBlk y = blockOfCoord pf.mfr.blockEquiv col; rw [(Finset.mem_filter.mp hy).2, hcol])]
  have hW_diag : ∀ j j' : outAct, outBlk j = outBlk j' → W j j' = if j = j' then 1 else 0 := by
    intro j j' heq
    let h := outBlk j
    have hdiff := hli_blk h (fun x => W j x.1 - if j = x.1 then 1 else 0) (fun col hcol => ?_) ⟨j', heq.symm⟩
    · exact sub_eq_zero.mp hdiff
    · have h1 : (W * (T * (E_in * pf.mfr.M))) j col = E_out j col := by
        rw [hWA]; exact hR_diag j col (by rw [hcol])
      rw [Matrix.mul_apply] at h1
      have hsum_filt : (∑ j'' : outAct, W j j'' * (T * (E_in * pf.mfr.M)) j'' col) =
          ∑ x : {x : outAct // outBlk x = h}, W j x.1 * E_out x.1 col := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j'' : outAct => outBlk j'' = h))
          (fun j'' _ hnot => by
            have hne : outBlk j'' ≠ h := fun h' => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
            rcases lt_or_gt_of_ne hne with hlt'' | hgt''
            · rw [hupT j'' col (by change outBlk j'' < blockOfCoord pf.mfr.blockEquiv col; rw [hcol]; exact hlt''), mul_zero]
            · rw [hW_upper j j'' hgt'', zero_mul])]
        refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
          (fun y hy => ?_)
        rw [hdiagT y col (by change outBlk y = blockOfCoord pf.mfr.blockEquiv col; rw [(Finset.mem_filter.mp hy).2, hcol])]
      rw [hsum_filt] at h1
      have hdelta : ∑ x : {x : outAct // outBlk x = h}, (if j = x.1 then (1 : EM spec.base pf.M) else 0) * E_out x.1 col =
          E_out j col := by
        rw [Finset.sum_eq_single (⟨j, rfl⟩ : {x : outAct // outBlk x = h})]
        · simp
        · intro x _ hne
          have hne' : j ≠ x.1 := fun h' => hne (Subtype.ext h'.symm)
          simp [hne']
        · intro h'; exact absurd (Finset.mem_univ (⟨j, rfl⟩ : {x : outAct // outBlk x = h})) h'
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [h1, hdelta, sub_self]
  have hW_det : W.det = 1 := det_unit_blockLowerTriangular outBlk W hW_upper hW_diag
  -- Now `R_re = W * T`, so `(R_re.submatrix id eTri).det = W.det * (T.submatrix id eTri).det = detAt`!
  have hRre_eq : R_re = W * T := by
    dsimp only [W]; rw [Matrix.mul_assoc, hTT', Matrix.mul_one]
  have hsub_mul : R_re.submatrix id eTri = W * (T.submatrix id eTri) := by
    apply Matrix.ext; intro a b
    simp only [hRre_eq, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  have hdet_sub : (R_re.submatrix id eTri).det =
      pf.mfr.detAt (eG g) u_i (l : ℝ) := by
    rw [hsub_mul, Matrix.det_mul, hW_det, one_mul, hdetT]
  -- Relate `(R_re.submatrix id eTri).det = ± R_l.det` via permutation `σ = e_out.trans (eTri.trans e_in.symm)`!
  let σ : Equiv.Perm S_l := e_out.trans (eTri.trans e_in.symm)
  have hperm_mat : (R_re.submatrix id eTri).reindex e_out.symm e_out.symm =
      R_l.submatrix id σ := by
    apply Matrix.ext; intro a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, id_eq, R_re, σ,
      Equiv.trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  have hdet_perm : (R_re.submatrix id eTri).det = (Equiv.Perm.sign σ : EM spec.base pf.M) * R_l.det := by
    rw [← Matrix.det_reindex_self e_out.symm (R_re.submatrix id eTri), hperm_mat]
    simpa [Matrix.submatrix_id_id] using (Matrix.det_permute' σ R_l)
  rw [hdet_perm] at hdet_sub
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · left; rw [hs, Units.val_one, Int.cast_one, one_mul] at hdet_sub; exact hdet_sub
  · right
    rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hdet_sub
    rw [← hdet_sub, neg_neg]

lemma R_piece_mul_M_det_ne_zero {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) :
    ((R_piece fsp i g * pf.mfr.M).submatrix (slotOutEquiv fsp i g).symm id).det ≠ 0 := by
  let A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (EM spec.base pf.M) :=
    (R_piece fsp i g * pf.mfr.M).submatrix (slotOutEquiv fsp i g).symm id
  let Linv : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (EM spec.base pf.M) :=
    Matrix.fromBlocks (symPowMat (2 * pf.m) (((markMatEM spec pf.M).map g⁻¹.toRingHom)⁻¹)) 0 0 1
  have hAL : (A * Linv).det = 1 := by
    refine det_unit_blockLowerTriangular (blockOfCoord pf.mfr.blockEquiv) (A * Linv) ?_ ?_
    · intro x y hlt
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hbz : blockOfCoord pf.mfr.blockEquiv z = blockOfCoord pf.mfr.blockEquiv y
      · have hA0 : A x z = 0 := by
          dsimp only [A, Matrix.submatrix_apply, id_eq]
          exact (R_piece_mul_M_props fsp i g ((slotOutEquiv fsp i g).symm x) z).1
            (by rw [Equiv.apply_symm_apply, hbz]; exact hlt)
        rw [hA0, zero_mul]
      · have hL0 : Linv z y = 0 := by
          cases z with
          | inl kz =>
            cases y with
            | inl ky => exact absurd rfl hbz
            | inr hy => simp [Linv]
          | inr hz =>
            cases y with
            | inl ky => simp [Linv]
            | inr hy =>
              have hne : hz ≠ hy := fun h => hbz (by subst h; rfl)
              simp [Linv, Matrix.one_apply_ne hne]
        rw [hL0, mul_zero]
    · intro x y heq
      have hterm : ∀ z, A x z * Linv z y = L_target pf g x z * Linv z y := fun z => by
        by_cases hbz : blockOfCoord pf.mfr.blockEquiv z = blockOfCoord pf.mfr.blockEquiv y
        · have hAeq : A x z = L_target pf g x z := by
            dsimp only [A, Matrix.submatrix_apply, id_eq]
            have h := (R_piece_mul_M_props fsp i g ((slotOutEquiv fsp i g).symm x) z).2
              (by rw [Equiv.apply_symm_apply, hbz]; exact heq)
            rwa [Equiv.apply_symm_apply] at h
          rw [hAeq]
        · have hL0 : Linv z y = 0 := by
            cases z with
            | inl kz =>
              cases y with
              | inl ky => exact absurd rfl hbz
              | inr hy => simp [Linv]
            | inr hz =>
              cases y with
              | inl ky => simp [Linv]
              | inr hy =>
                have hne : hz ≠ hy := fun h => hbz (by subst h; rfl)
                simp [Linv, Matrix.one_apply_ne hne]
          rw [hL0, mul_zero, mul_zero]
      rw [Matrix.mul_apply, Finset.sum_congr rfl fun z _ => hterm z, ← Matrix.mul_apply,
        L_target_mul_inv pf g, Matrix.one_apply]
  intro h0
  rw [Matrix.det_mul, h0, zero_mul] at hAL
  exact zero_ne_one hAL

/-- Existence of a SINGLE positive rational integer `C_clear : ℕ` (`0 < C_clear`) simultaneously
clearing denominators of `symMatrix (2 * m) (markMatEM spec pf.M)` AND `R_opt fsp o g x y * (a y)⁻¹`
for ALL `o : Option (Fin fsp.N_part)`, `g : Gal(E/ℚ)`, `x y : pf.pres.ιP`! -/
theorem exists_global_clear_portal {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) :
    ∃ C_clear : ℕ, 0 < C_clear ∧
      (∀ k₁ j₁ : Fin (2 * pf.m + 1),
        ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
          (C_clear : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁) ∧
      (∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
        ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
          (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹)) := by
  let idx := (Fin (2 * pf.m + 1) × Fin (2 * pf.m + 1)) ⊕
    (Option (Fin fsp.N_part) × Gal(EM spec.base pf.M / ℚ) × pf.pres.ιP × pf.pres.ιP)
  let fn : idx → EM spec.base pf.M := Sum.elim
    (fun kj => symMatrix (2 * pf.m) (markMatEM spec pf.M) kj.1 kj.2)
    (fun q => R_opt fsp q.1 q.2.1 q.2.2.1 q.2.2.2 * (a q.2.2.2 : EM spec.base pf.M)⁻¹)
  obtain ⟨C, hC, hclear⟩ := exists_nat_clear_finite fn
  exact ⟨C, hC,
    fun k₁ j₁ => hclear (Sum.inl (k₁, j₁)),
    fun o g x y => hclear (Sum.inr (o, g, x, y))⟩

/-- Polymorphic independence helper for `reqNew`: if the trailing `r_tot = k_pkt` columns at each
distinct slot `a : α` form an integral matrix `Y a` with nonzero determinant over `K`, then `req.Indep`! -/
private lemma localReq_indep_of_trailing_det_ne_zero
    {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {α : Type*} [Fintype α] {r_tot : ℕ}
    (slot_α : α → AlignedSlot p K) (hslot_inj : Function.Injective slot_α)
    (req : LocalReq p K ((_ : Fin r_tot) × α) (r_tot + r_tot))
    (hslot : ∀ x, req.slot x = slot_α x.2)
    (Y : α → Matrix (Fin r_tot) (Fin r_tot) (𝓞 K))
    (hrow : ∀ (j : Fin r_tot) (a : α) (t : Fin r_tot),
      req.row ⟨j, a⟩ (Fin.natAdd r_tot t) = (fontaineModel p).const K (Y a j t))
    (hdet : ∀ a : α, ((Y a).det : K) ≠ 0) :
    req.Indep := by
  rintro ⟨j₀, a₀⟩ _
  let w : Fin (r_tot + r_tot) → SCoef p K :=
    Fin.addCases (fun _ => 0) (fun t => (fontaineModel p).const K ((Y a₀).adjugate t j₀))
  have hdot : ∀ j : Fin r_tot,
      ∑ c : Fin (r_tot + r_tot), req.row ⟨j, a₀⟩ c * w c =
        (fontaineModel p).const K (if j = j₀ then (Y a₀).det else 0) := fun j => by
    rw [Fin.sum_univ_add]
    have hleft : ∑ c : Fin r_tot, req.row ⟨j, a₀⟩ (Fin.castAdd r_tot c) * w (Fin.castAdd r_tot c) = 0 :=
      Finset.sum_eq_zero fun c _ => by simp [w]
    rw [hleft, zero_add]
    have hright : ∑ t : Fin r_tot, req.row ⟨j, a₀⟩ (Fin.natAdd r_tot t) * w (Fin.natAdd r_tot t) =
        (fontaineModel p).const K ((Y a₀ * (Y a₀).adjugate) j j₀) := by
      rw [Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hrow j a₀ t, map_mul]
      dsimp only [w]
      rw [Fin.addCases_right]
    rw [hright, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hj : j = j₀
    · rw [ite_eq_left hj, ite_eq_left hj, mul_one]
    · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
  refine ⟨w, ?_, ?_⟩
  · rw [hdot j₀, ite_eq_left rfl, hslot ⟨j₀, a₀⟩]
    intro h0
    have h1 : (fontaineModel p).ev (slot_α a₀).1 (slot_α a₀).2
        ((fontaineModel p).const K (Y a₀).det) = 0 := by
      change ((evOC (p := p) (K := K) (slot_α a₀).1 (slot_α a₀).2
        ((fontaineModel p).const K (Y a₀).det) : OC p) : ℂ_[p]) = 0
      rw [h0]; rfl
    rw [(fontaineModel p).ev_const (slot_α a₀).1 (slot_α a₀).2 (Y a₀).det] at h1
    exact hdet a₀ ((slot_α a₀).2.injective (h1.trans (map_zero _).symm))
  · rintro ⟨j, a⟩ hne hsb _
    rw [hslot ⟨j, a⟩, hslot ⟨j₀, a₀⟩] at hsb
    have ha : a = a₀ := hslot_inj hsb
    subst ha
    have hj : j ≠ j₀ := fun h => hne (by subst h; rfl)
    rw [hdot j, ite_eq_right hj, map_zero]

/-- Polymorphic helper: `filteredRowDet` of an empty matrix is `1`. -/
private lemma filteredRowDet_of_isEmpty
    {α : Type*} [Fintype α] {s : α → Prop} [DecidablePred s] [IsEmpty (Subtype s)]
    {R : Type*} [CommRing R] (M : Matrix (Subtype s) (Subtype s) R) :
    filteredRowDet M = 1 :=
  Matrix.det_isEmpty

/-- Polymorphic evaluation of `filteredRowDet` of a constant integral matrix `Z : Matrix (Subtype s) (Subtype s) (𝓞 K)`
evaluated via `evOC τ.1 τ.2 ∘ (fontaineModel p).const K`. -/
private lemma filteredRowDet_const_eval
    {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
    {α : Type*} [Fintype α] {s : α → Prop} [DecidablePred s]
    (τ : AlignedSlot p K) (Z : Matrix (Subtype s) (Subtype s) (𝓞 K))
    (M_oc : Matrix (Subtype s) (Subtype s) (OC p))
    (hM : ∀ a b, M_oc a b = evOC (p := p) (K := K) τ.1 τ.2 ((fontaineModel p).const K (Z a b))) :
    ((filteredRowDet M_oc : OC p) : ℂ_[p]) = τ.2 (Z.det : K) ∧
    (filteredRowDet M_oc ≠ 0 ↔ (Z.det : K) ≠ 0) ∧
    ((Z.det : K) ≠ 0 → (valDomainOC p).val (filteredRowDet M_oc) = -Real.log ‖τ.2 (Z.det : K)‖) := by
  let φ : 𝓞 K →+* OC p := (evOC (p := p) (K := K) τ.1 τ.2).comp ((fontaineModel p).const K)
  have hM_eq : M_oc = φ.mapMatrix Z := Matrix.ext fun a b => hM a b
  have hdet_oc : filteredRowDet M_oc = φ Z.det := by
    change M_oc.det = φ Z.det
    rw [hM_eq, ← RingHom.map_det φ Z]
  have hcoe : ((filteredRowDet M_oc : OC p) : ℂ_[p]) = τ.2 (Z.det : K) := by
    rw [hdet_oc]
    exact (fontaineModel p).ev_const τ.1 τ.2 Z.det
  have hne_iff : filteredRowDet M_oc ≠ 0 ↔ (Z.det : K) ≠ 0 := by
    constructor
    · intro hne h0
      apply hne
      apply Subtype.ext
      rw [hcoe, h0, map_zero]; rfl
    · intro hne h0
      apply hne
      have h1 : τ.2 (Z.det : K) = 0 := by rw [← hcoe, h0]; rfl
      exact τ.2.injective (h1.trans (map_zero _).symm)
  refine ⟨hcoe, hne_iff, fun hne => ?_⟩
  have hne_oc : filteredRowDet M_oc ≠ 0 := hne_iff.mpr hne
  simp only [valDomainOC, ite_eq_right hne_oc, hcoe]

/-- Polymorphic helper: if `M_oc` on `Subtype s` is `evOC τ` of a constant integral matrix `Z` whose
image in `K` equals `(C_clear : K) • (R_l * diag d_l)` reindexed along `eS : Subtype s ≃ S_l`,
then `filteredRowDet M_oc ≠ 0` and `(valDomainOC p).val (filteredRowDet M_oc)` is evaluated directly
without EVER unfolding `K`! -/
private lemma filteredRowDet_diag_scaled_eval
    {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
    {α S_l : Type*} [Fintype α] [Fintype S_l] [DecidableEq S_l] {s : α → Prop} [DecidablePred s]
    (τ : AlignedSlot p K) (eS : Subtype s ≃ S_l)
    (C_clear : ℕ) (hC : 0 < C_clear)
    (R_l : Matrix S_l S_l K) (d_l : S_l → K)
    (Z : Matrix (Subtype s) (Subtype s) (𝓞 K))
    (M_oc : Matrix (Subtype s) (Subtype s) (OC p))
    (hM : ∀ a b, M_oc a b = evOC (p := p) (K := K) τ.1 τ.2 ((fontaineModel p).const K (Z a b)))
    (hZ : ∀ a b, (Z a b : K) = (C_clear : K) * (R_l (eS a) (eS b) * d_l (eS b)))
    (hR_ne : R_l.det ≠ 0) (hd_ne : ∀ y : S_l, d_l y ≠ 0) :
    filteredRowDet M_oc ≠ 0 ∧
    (valDomainOC p).val (filteredRowDet M_oc) =
      -Real.log ‖τ.2 ((C_clear : K) ^ Fintype.card S_l * R_l.det * ∏ y : S_l, d_l y)‖ := by
  have hZ_map : (algebraMap (𝓞 K) K).mapMatrix Z =
      ((C_clear : K) • (R_l * Matrix.diagonal d_l)).reindex eS.symm eS.symm := by
    apply Matrix.ext; intro a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Equiv.symm_symm]
    exact hZ a b
  have hdet_Z : (Z.det : K) = (C_clear : K) ^ Fintype.card S_l * R_l.det * ∏ y : S_l, d_l y := by
    change (algebraMap (𝓞 K) K) Z.det = _
    rw [RingHom.map_det, hZ_map, Matrix.det_reindex_self, Matrix.det_smul, Matrix.det_mul,
      Matrix.det_diagonal, ← mul_assoc]
  have hC_ne : (C_clear : K) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hZ_ne : (Z.det : K) ≠ 0 := by
    rw [hdet_Z]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hC_ne) hR_ne)
      (Finset.prod_ne_zero_iff.mpr fun y _ => hd_ne y)
  have hfe := filteredRowDet_const_eval τ Z M_oc hM
  refine ⟨hfe.2.1.mpr hZ_ne, ?_⟩
  rw [hfe.2.2 hZ_ne, hdet_Z]

/-- Polymorphic helper: `C`-scaling (`0 < C`) preserves `LocalReq.Indep` for any rank-1 scalar request
with `row = 1`. -/
private lemma scaleNat_scalar_indep
    {p : Nat.Primes} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {α : Type*} [Fintype α]
    (req : LocalReq p K α 1) (hInd : req.Indep) (hrow : ∀ a, req.row a 0 = 1)
    {C : ℕ} (hC : 0 < C) :
    (req.scaleNat C).Indep := by
  intro a ha
  refine ⟨fun _ => 1, ?_, ?_⟩
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, LocalReq.scaleNat,
      hrow a, mul_one]
    intro h0
    have h1 : (C : ℂ_[p]) = 0 := by
      have hcoe := congrArg Subtype.val h0
      have h2 : ((evOC (p := p) (K := K) (req.slot a).1 (req.slot a).2 (C : SCoef p K) : OC p) : ℂ_[p]) =
          (C : ℂ_[p]) := by
        rw [map_natCast]; exact map_natCast (OC p).subtype C
      simpa [h2] using hcoe
    exact hC.ne' (Nat.cast_eq_zero.mp h1)
  · intro b hba hsb hb
    exfalso
    obtain ⟨w, hw1, hw2⟩ := hInd a ha
    have hw0 := hw2 b hba hsb hb
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hrow b, one_mul] at hw0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hrow a, one_mul,
      hw0, map_zero] at hw1
    exact hw1 rfl

/-- Uniform upper cutoff `B_top` for the portal level determinants (`pf.mfr.Z_max ≤ B_top` and
`fsp.qPktNat i g p ≤ B_top` for every `i, g, p`). -/
def framePortalBTop {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) : ℕ :=
  max pf.mfr.Z_max
    (Finset.univ.sup fun igp : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) × pf.pres.ιP =>
      fsp.qPktNat igp.1 igp.2.1 igp.2.2)

lemma framePortalBTop_ge_Z_max {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf) :
    pf.mfr.Z_max ≤ framePortalBTop fsp :=
  le_max_left _ _

lemma framePortalBTop_ge_qPkt {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)) (p : pf.pres.ιP) :
    fsp.qPktNat i g p ≤ framePortalBTop fsp :=
  (Finset.le_sup (f := fun igp : Fin fsp.N_part × Gal(EM spec.base pf.M / ℚ) × pf.pres.ιP =>
      fsp.qPktNat igp.1 igp.2.1 igp.2.2) (Finset.mem_univ (i, g, p))).trans (le_max_right _ _)

/-- Per-packet scalar request list `req_i m j` at finite place `v` for `PortalOverlap.thm_B4_triportal`. -/
def framePortalReqI {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (j : Fin (Fintype.card pf.pres.ιP)) :
    LocalReq v.resPrime (EM spec.base pf.M) (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) 1 :=
  reqOfProfile (pf := pf) v pieceAt
    (fun i g => fsp.qPktNat i g ((Fintype.equivFin pf.pres.ιP).symm j)) m

/-- Full slot set `S_chg m` at finite place `v` for `PortalOverlap.thm_B4_triportal`. -/
def framePortalSChg (pf : PresentedFrame spec) (v : FinPlace (EM spec.base pf.M)) (S_max : ℕ) :
    Finset (AlignedSlot v.resPrime (EM spec.base pf.M)) :=
  Finset.univ.image (fun sg : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ) => (sg.1.val, Jets.emb v sg.2⁻¹))

/-- Filtration-preserving portal row-change matrix `M_chg m` at finite place `v` for `thm_B4_triportal`. -/
def framePortalMChg {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    {C_clear : ℕ}
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    ((_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ))) →
    ((_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ))) →
    SCoef v.resPrime (EM spec.base pf.M) :=
  let eP := Fintype.equivFin pf.pres.ιP
  fun x y =>
    if x.2 = y.2 then
      (fontaineModel v.resPrime).const (EM spec.base pf.M)
        (hclearR (pieceAt m x.2.1) x.2.2 (eP.symm x.1) (eP.symm y.1)).choose
    else 0

/-- Row-changed request list `reqNew m` at finite place `v` for `PortalOverlap.thm_B4_triportal`. -/
def framePortalReqNew {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ}
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    LocalReq v.resPrime (EM spec.base pf.M)
      ((_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)))
      (Fintype.card pf.pres.ιP + frameTotalRank pf) where
  slot := (reqGr (framePortalReqI fsp v pieceAt m) (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v)).slot
  order := (reqGr (framePortalReqI fsp v pieceAt m) (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v)).order
  row x c := ∑ y, framePortalMChg fsp a hclearR v pieceAt m x y *
    (reqGr (framePortalReqI fsp v pieceAt m) (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v)).row y c

/-- Output block assignment `reqBlock m` for `PortalOverlap.thm_B4_triportal`. -/
def framePortalReqBlock {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    {K_p S_max : ℕ} (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    ((_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ))) →
      Fin (frameNumBlocks pf) :=
  fun x => blockOfCoord pf.mfr.blockEquiv
    (slotOutEquivOpt fsp (pieceAt m x.2.1) x.2.2 ((Fintype.equivFin pf.pres.ιP).symm x.1))

/-- Leading block request list `reqLead m blk` for `PortalOverlap.thm_B4_triportal`. -/
def framePortalReqLead {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ}
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (blk : Fin (frameNumBlocks pf)) :
    LocalReq v.resPrime (EM spec.base pf.M)
      {x : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
        framePortalReqBlock fsp pieceAt m x = blk}
      (frameBlocks fsp blk).rank where
  slot x := (framePortalReqNew fsp a ha_int hclearR v pieceAt m).slot x.1
  order x := (framePortalReqNew fsp a ha_int hclearR v pieceAt m).order x.1
  row x l := (framePortalReqNew fsp a ha_int hclearR v pieceAt m).row x.1
    (Fin.natAdd (Fintype.card pf.pres.ιP) (frameFlatBlockEquiv fsp blk l).1)

/-- Functoriality of `ShortRows.symMatrix` under any field ring homomorphism. -/
private lemma symMatrix_map_ringHom {K₁ K₂ : Type} [Field K₁] [Field K₂]
    (N : ℕ) (f : K₁ →+* K₂) (A : Matrix (Fin 2) (Fin 2) K₁) (k j : Fin (N + 1)) :
    f (symMatrix N A k j) = symMatrix N (A.map f) k j := by
  simp only [symMatrix, map_sum, apply_ite f, map_mul, map_pow, map_natCast, map_zero, Matrix.map_apply]

/-- Helper: exact evaluation of the trailing `y`-columns of `framePortalReqNew` as a single
`const` of an integral element of `𝓞 (EM spec.base pf.M)`! -/
private lemma framePortalReqNew_trailing_eq_const {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ}
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (j₁ : Fin (Fintype.card pf.pres.ιP))
    (s : Fin (S_max + 1)) (g : Gal(EM spec.base pf.M / ℚ)) (t : Fin (frameTotalRank pf)) :
    let eP := Fintype.equivFin pf.pres.ιP
    let Z_ent : 𝓞 (EM spec.base pf.M) :=
      ∑ j₂ : Fin (Fintype.card pf.pres.ιP),
        (hclearR (pieceAt m s) g (eP.symm j₁) (eP.symm j₂)).choose *
          rowIntGr (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v) j₂
            (Fin.natAdd (Fintype.card pf.pres.ιP) t)
    (framePortalReqNew fsp a ha_int hclearR v pieceAt m).row ⟨j₁, (s, g)⟩
        (Fin.natAdd (Fintype.card pf.pres.ιP) t) =
      (fontaineModel v.resPrime).const (EM spec.base pf.M) Z_ent ∧
    (Z_ent : EM spec.base pf.M) = (C_clear : EM spec.base pf.M) *
      ∑ l : Fin (frameTotalRank pf),
        (R_opt fsp (pieceAt m s) g * pf.mfr.M) (eP.symm j₁) (frameFlatEquiv pf l) *
          (frameFlagMatInvFlat pf v l t : EM spec.base pf.M) := by
  intro eP Z_ent
  have ha_coe_ne : ∀ p : pf.pres.ιP, (a p : EM spec.base pf.M) ≠ 0 := fun p =>
    RingOfIntegers.coe_ne_zero_iff.mpr (ha_ne p)
  constructor
  · change ∑ y : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)),
        framePortalMChg fsp a hclearR v pieceAt m ⟨j₁, (s, g)⟩ y *
          (fontaineModel v.resPrime).const (EM spec.base pf.M)
            (rowIntGr (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v) y.1
              (Fin.natAdd (Fintype.card pf.pres.ιP) t)) =
      (fontaineModel v.resPrime).const (EM spec.base pf.M) Z_ent
    rw [Fintype.sum_sigma]
    have hinner : ∀ j₂ : Fin (Fintype.card pf.pres.ιP),
        (∑ sg : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ),
          framePortalMChg fsp a hclearR v pieceAt m ⟨j₁, (s, g)⟩ ⟨j₂, sg⟩ *
            (fontaineModel v.resPrime).const (EM spec.base pf.M)
              (rowIntGr (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v) j₂
                (Fin.natAdd (Fintype.card pf.pres.ιP) t))) =
        (fontaineModel v.resPrime).const (EM spec.base pf.M)
          ((hclearR (pieceAt m s) g (eP.symm j₁) (eP.symm j₂)).choose *
            rowIntGr (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v) j₂
              (Fin.natAdd (Fintype.card pf.pres.ιP) t)) := fun j₂ => by
      rw [Finset.sum_eq_single (s, g)]
      · dsimp only [framePortalMChg]; rw [ite_eq_left rfl, ← map_mul]
      · intro sg _ hne
        dsimp only [framePortalMChg]; rw [ite_eq_right hne.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ (s, g)) h
    simp_rw [hinner]
    rw [← map_sum]
  · change (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) Z_ent = _
    dsimp only [Z_ent]
    rw [map_sum]
    have hrowInt : ∀ j₂ : Fin (Fintype.card pf.pres.ιP),
        (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))
          (rowIntGr (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v) j₂
            (Fin.natAdd (Fintype.card pf.pres.ιP) t)) =
        (a (eP.symm j₂) : EM spec.base pf.M) *
          ∑ l : Fin (frameTotalRank pf),
            pf.mfr.M (eP.symm j₂) (frameFlatEquiv pf l) *
              (frameFlagMatInvFlat pf v l t : EM spec.base pf.M) := fun j₂ => by
      simp only [rowIntGr, Fin.addCases_right, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      change (L_pkt_flat a ha_int j₂ l : EM spec.base pf.M) * _ = _
      rw [L_pkt_flat_coe, mul_assoc]
    have hterm : ∀ j₂ : Fin (Fintype.card pf.pres.ιP),
        (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))
          ((hclearR (pieceAt m s) g (eP.symm j₁) (eP.symm j₂)).choose *
            rowIntGr (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v) j₂
              (Fin.natAdd (Fintype.card pf.pres.ιP) t)) =
        (C_clear : EM spec.base pf.M) *
          ∑ l : Fin (frameTotalRank pf),
            (R_opt fsp (pieceAt m s) g (eP.symm j₁) (eP.symm j₂) *
              pf.mfr.M (eP.symm j₂) (frameFlatEquiv pf l)) *
              (frameFlagMatInvFlat pf v l t : EM spec.base pf.M) := fun j₂ => by
      rw [map_mul, hrowInt j₂]
      change ((hclearR (pieceAt m s) g (eP.symm j₁) (eP.symm j₂)).choose : EM spec.base pf.M) * _ = _
      rw [(hclearR (pieceAt m s) g (eP.symm j₁) (eP.symm j₂)).choose_spec]
      rw [mul_assoc, ← mul_assoc _ (a (eP.symm j₂) : EM spec.base pf.M),
        mul_assoc (R_opt fsp (pieceAt m s) g (eP.symm j₁) (eP.symm j₂)),
        inv_mul_cancel₀ (ha_coe_ne (eP.symm j₂)), mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, Matrix.mul_apply, ← Equiv.sum_comp eP.symm]

/-- Helper: `symFlagMatrixInvInt pf v` equals `symFlagMatrixInt (2 * pf.m) (flagMatZ⁻¹)` for EVERY `v`. -/
private lemma symFlagMatrixInvInt_eq_symFlagMatrixInt (pf : PresentedFrame spec)
    (v : FinPlace (EM spec.base pf.M)) :
    symFlagMatrixInvInt pf v =
      symFlagMatrixInt (2 * pf.m) (fun i j => ((flagMatZ pf v)⁻¹ i j : 𝓞 (EM spec.base pf.M))) := by
  unfold symFlagMatrixInvInt
  by_cases hv : v ∈ pf.V_set
  · rw [ite_eq_left hv]
  · rw [ite_eq_right hv]
    apply Matrix.ext; intro k₁ j₁
    apply RingOfIntegers.coe_injective
    have hZ : flagMatZ pf v = 1 := ite_eq_right hv
    have hZinv : (flagMatZ pf v)⁻¹ = 1 := by
      rw [hZ]; exact Matrix.inv_eq_right_inv (Matrix.mul_one _)
    change ((1 : Matrix (Fin (2 * pf.m + 1)) (Fin (2 * pf.m + 1)) (𝓞 (EM spec.base pf.M))) k₁ j₁ : EM spec.base pf.M) =
      (symFlagMatrixInt (2 * pf.m) (fun i j => ((flagMatZ pf v)⁻¹ i j : 𝓞 (EM spec.base pf.M))) k₁ j₁ : EM spec.base pf.M)
    rw [symFlagMatrixInt_coe_eq_symMatrix]
    have hmat : (Matrix.of fun i j => (((flagMatZ pf v)⁻¹ i j : 𝓞 (EM spec.base pf.M)) : EM spec.base pf.M)) =
        (1 : Matrix (Fin 2) (Fin 2) (EM spec.base pf.M)) := by
      rw [hZinv]; apply Matrix.ext; intro i j
      simp [Matrix.one_apply]
    rw [hmat, symMatrix_one]
    simp [Matrix.one_apply]

/-- Helper: block-diagonal `frameFlagMatInvFlat` acts as `symFlagMatrixInvInt` on `Fin.castAdd`
and as `1` on `Fin.natAdd`. -/
private lemma frameFlagMatInvFlat_apply_castAdd (pf : PresentedFrame spec)
    (v : FinPlace (EM spec.base pf.M)) (l : Fin (frameTotalRank pf)) (t_sym : Fin (2 * pf.m + 1)) :
    frameFlagMatInvFlat pf v l (Fin.castAdd (Fintype.card pf.pres.ιH) t_sym) =
      Fin.addCases (motive := fun _ => 𝓞 (EM spec.base pf.M))
        (fun l_sym => symFlagMatrixInvInt pf v l_sym t_sym)
        (fun _ => 0) l := by
  refine Fin.addCases (motive := fun l =>
      frameFlagMatInvFlat pf v l (Fin.castAdd (Fintype.card pf.pres.ιH) t_sym) =
      Fin.addCases (motive := fun _ => 𝓞 (EM spec.base pf.M))
        (fun l_sym => symFlagMatrixInvInt pf v l_sym t_sym) (fun _ => 0) l)
    (fun l_sym => by
      simp [frameFlagMatInvFlat, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd])
    (fun l_sc => by
      simp [frameFlagMatInvFlat, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]) l

private lemma frameFlagMatInvFlat_apply_natAdd (pf : PresentedFrame spec)
    (v : FinPlace (EM spec.base pf.M)) (l : Fin (frameTotalRank pf)) (t_sc : Fin (Fintype.card pf.pres.ιH)) :
    frameFlagMatInvFlat pf v l (Fin.natAdd (2 * pf.m + 1) t_sc) =
      Fin.addCases (motive := fun _ => 𝓞 (EM spec.base pf.M))
        (fun _ => 0)
        (fun l_sc => if l_sc = t_sc then 1 else 0) l := by
  refine Fin.addCases (motive := fun l =>
      frameFlagMatInvFlat pf v l (Fin.natAdd (2 * pf.m + 1) t_sc) =
      Fin.addCases (motive := fun _ => 𝓞 (EM spec.base pf.M))
        (fun _ => 0) (fun l_sc => if l_sc = t_sc then 1 else 0) l)
    (fun l_sym => by
      simp [frameFlagMatInvFlat, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd])
    (fun l_sc => by
      simp [frameFlagMatInvFlat, Matrix.reindex_apply, Matrix.submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, Matrix.one_apply]) l

/-- Helper extracting the symmetric coordinate `k_idx : Fin (2m+1)` from `y : Fin (2m+1) ⊕ ιH`
knowing `blockOfCoord y = sym_blk`. -/
private def extractSymIdx (pf : PresentedFrame spec) :
    (y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) →
    blockOfCoord pf.mfr.blockEquiv y = pf.mfr.blockEquiv.symm none → Fin (2 * pf.m + 1)
  | Sum.inl k_idx, _ => k_idx
  | Sum.inr h_idx, hblk =>
    False.elim (by
      have h1 : Option.some h_idx = none := pf.mfr.blockEquiv.symm.injective hblk
      cases h1)

/-- Equivalence between `{x // framePortalReqBlock fsp pieceAt m x = sym_blk}` and
`(Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ)`. -/
def framePortalSymLeadEquiv {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    {K_p S_max : ℕ} (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    ((Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ)) ≃
      {x : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
        framePortalReqBlock fsp pieceAt m x = pf.mfr.blockEquiv.symm none} where
  toFun := fun ⟨⟨s, k_rev⟩, g⟩ =>
    ⟨⟨Fintype.equivFin pf.pres.ιP ((slotOutEquivOpt fsp (pieceAt m s) g).symm (Sum.inl k_rev.rev)),
      (s, g)⟩, by
      dsimp only [framePortalReqBlock]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rfl⟩
  invFun := fun ⟨⟨j, ⟨s, g⟩⟩, hblk⟩ =>
    ⟨⟨s, (extractSymIdx pf (slotOutEquivOpt fsp (pieceAt m s) g ((Fintype.equivFin pf.pres.ιP).symm j)) hblk).rev⟩, g⟩
  left_inv := fun ⟨⟨s, k_rev⟩, g⟩ => by
    have h1 : ∀ (y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH)
        (hy : blockOfCoord pf.mfr.blockEquiv y = pf.mfr.blockEquiv.symm none),
        y = Sum.inl k_rev.rev → (extractSymIdx pf y hy).rev = k_rev := by
      intro y hy hyeq; subst hyeq; exact Fin.rev_rev k_rev
    have heq : slotOutEquivOpt fsp (pieceAt m s) g
        ((Fintype.equivFin pf.pres.ιP).symm
          (Fintype.equivFin pf.pres.ιP ((slotOutEquivOpt fsp (pieceAt m s) g).symm (Sum.inl k_rev.rev)))) =
        Sum.inl k_rev.rev := by
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact Prod.ext (Prod.ext rfl (h1 _ _ heq)) rfl
  right_inv := fun ⟨⟨j, ⟨s, g⟩⟩, hblk⟩ => by
    apply Subtype.ext
    dsimp only
    have h1 : ∀ (y : Fin (2 * pf.m + 1) ⊕ pf.pres.ιH)
        (hy : blockOfCoord pf.mfr.blockEquiv y = pf.mfr.blockEquiv.symm none),
        Sum.inl (extractSymIdx pf y hy).rev.rev = y := by
      intro y hy
      cases y with
      | inl k_idx => simp [extractSymIdx]
      | inr h_idx => exact False.elim (by have h := pf.mfr.blockEquiv.symm.injective hy; cases h)
    rw [h1 _ hblk, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private lemma framePortalSymLeadEquiv_apply {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    {K_p S_max : ℕ} (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (s : Fin (S_max + 1)) (k_rev : Fin (2 * pf.m + 1)) (g : Gal(EM spec.base pf.M / ℚ)) :
    (framePortalSymLeadEquiv fsp pieceAt m ((s, k_rev), g)).1 =
      ⟨Fintype.equivFin pf.pres.ιP ((slotOutEquivOpt fsp (pieceAt m s) g).symm (Sum.inl k_rev.rev)),
        (s, g)⟩ := rfl

/-- Equivalence between `{x // framePortalReqBlock fsp pieceAt m x = sc_blk h₀}` and
`Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)`. -/
def framePortalScLeadEquiv {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    {K_p S_max : ℕ} (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (h₀ : pf.pres.ιH) :
    (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) ≃
      {x : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
        framePortalReqBlock fsp pieceAt m x = pf.mfr.blockEquiv.symm (some h₀)} where
  toFun := fun ⟨s, g⟩ =>
    ⟨⟨Fintype.equivFin pf.pres.ιP ((slotOutEquivOpt fsp (pieceAt m s) g).symm (Sum.inr h₀)),
      (s, g)⟩, by
      dsimp only [framePortalReqBlock]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rfl⟩
  invFun := fun ⟨⟨_, ⟨s, g⟩⟩, _⟩ => (s, g)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨⟨j, ⟨s, g⟩⟩, hblk⟩ => by
    apply Subtype.ext
    dsimp only
    have hout : slotOutEquivOpt fsp (pieceAt m s) g ((Fintype.equivFin pf.pres.ιP).symm j) = Sum.inr h₀ := by
      cases h : slotOutEquivOpt fsp (pieceAt m s) g ((Fintype.equivFin pf.pres.ιP).symm j) with
      | inl k_idx =>
        dsimp only [framePortalReqBlock] at hblk; rw [h] at hblk
        exact absurd (pf.mfr.blockEquiv.symm.injective hblk) (by simp)
      | inr h' =>
        dsimp only [framePortalReqBlock] at hblk; rw [h] at hblk
        have heq := Option.some.inj (pf.mfr.blockEquiv.symm.injective hblk)
        exact congrArg Sum.inr heq
    rw [← hout, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private lemma framePortalScLeadEquiv_apply {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    {K_p S_max : ℕ} (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (h₀ : pf.pres.ιH) (s : Fin (S_max + 1)) (g : Gal(EM spec.base pf.M / ℚ)) :
    (framePortalScLeadEquiv fsp pieceAt m h₀ (s, g)).1 =
      ⟨Fintype.equivFin pf.pres.ιP ((slotOutEquivOpt fsp (pieceAt m s) g).symm (Sum.inr h₀)),
        (s, g)⟩ := rfl

/-- Exact match between `framePortalReqLead` at the symmetric block `none` and `symLeadReq`! -/
theorem framePortal_reqLead_sym_bridge {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearSym : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C_clear : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    let blk := pf.mfr.blockEquiv.symm none
    let reqL := framePortalReqLead fsp a ha_int hclearR v pieceAt m blk
    let reqS := symLeadReq fsp v hclearSym pieceAt m
    reqL.Indep ∧
    totalOrder reqL = totalOrder reqS ∧
    ∀ (hIndL : reqL.Indep) (u : ℝ),
      localColength reqL hIndL
          (fun j => u * frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp blk j).1) =
        localColength reqS (symLeadReq_indep fsp v hC hclearSym pieceAt m)
          (fun k_idx => u * (frameSymBlock fsp).flagWeights v k_idx) := by
  intro blk reqL reqS
  have hbridge := localColength_cast_rank (frameBlocks_rank_sym fsp).symm
    (framePortalSymLeadEquiv fsp pieceAt m) reqS reqL
    (fun ⟨⟨s, k_rev⟩, g⟩ => rfl)
    (fun ⟨⟨s, k_rev⟩, g⟩ => by
      dsimp only [reqL, reqS, framePortalReqLead, framePortalReqNew, reqGr, framePortalReqI,
        reqOfProfile, symLeadReq]
      rw [framePortalSymLeadEquiv_apply, Equiv.symm_apply_apply]
      cases ho : pieceAt m s with
      | none => rfl
      | some i =>
        dsimp only [Option.elim_some, slotOutEquivOpt]
        have hord := slotOutEquiv_order fsp i g ((slotOutEquiv fsp i g).symm (Sum.inl k_rev.rev))
        rw [Equiv.apply_symm_apply] at hord
        dsimp only [qOutNat, Sum.elim_inl] at hord
        rw [← hord, fsp.hqSym_eq i k_rev.rev, Fin.val_rev]
        have hk := k_rev.isLt
        have hsub : 2 * pf.m + 1 - (k_rev.val + 1) = 2 * pf.m - k_rev.val := by omega
        rw [hsub])
    (fun ⟨⟨s, k_rev⟩, g⟩ t_sym => by
      dsimp only [reqL, reqS, framePortalReqLead]
      rw [framePortalSymLeadEquiv_apply, frameFlatBlockEquiv_sym fsp t_sym]
      let eP := Fintype.equivFin pf.pres.ιP
      let j₁ := eP ((slotOutEquivOpt fsp (pieceAt m s) g).symm (Sum.inl k_rev.rev))
      obtain ⟨hrow_c, hZ_coe⟩ := framePortalReqNew_trailing_eq_const fsp a ha_ne ha_int hclearR v
        pieceAt m j₁ s g (Fin.castAdd (Fintype.card pf.pres.ιH) t_sym)
      rw [hrow_c]
      dsimp only [symLeadReq]
      congr 1
      apply RingOfIntegers.coe_injective
      change ((∑ j₂ : Fin (Fintype.card pf.pres.ιP),
        (hclearR (pieceAt m s) g (eP.symm j₁) (eP.symm j₂)).choose *
          rowIntGr (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v) j₂
            (Fin.natAdd (Fintype.card pf.pres.ιP) (Fin.castAdd (Fintype.card pf.pres.ιH) t_sym)) :
          𝓞 (EM spec.base pf.M)) : EM spec.base pf.M) = _
      rw [hZ_coe]
      -- Simplify LHS: only `Fin.castAdd _ l_sym` survives in `frameFlagMatInvFlat`, and `(R_opt * M)` equals `L_target`!
      have hsum_cast :
          (∑ l : Fin (frameTotalRank pf),
            (R_opt fsp (pieceAt m s) g * pf.mfr.M) (eP.symm j₁) (frameFlatEquiv pf l) *
              (frameFlagMatInvFlat pf v l (Fin.castAdd (Fintype.card pf.pres.ιH) t_sym) : EM spec.base pf.M)) =
          ∑ l_sym : Fin (2 * pf.m + 1),
            symPowMat (2 * pf.m) ((markMatEM spec pf.M).map g⁻¹.toRingHom) k_rev.rev l_sym.rev *
              (symFlagMatrixInvInt pf v l_sym t_sym : EM spec.base pf.M) := by
        rw [Fin.sum_univ_add]
        have hright0 : ∑ l_sc : Fin (Fintype.card pf.pres.ιH),
            (R_opt fsp (pieceAt m s) g * pf.mfr.M) (eP.symm j₁)
              (frameFlatEquiv pf (Fin.natAdd (2 * pf.m + 1) l_sc)) *
              (frameFlagMatInvFlat pf v (Fin.natAdd (2 * pf.m + 1) l_sc)
                (Fin.castAdd (Fintype.card pf.pres.ιH) t_sym) : EM spec.base pf.M) = 0 :=
          Finset.sum_eq_zero fun l_sc _ => by
            rw [frameFlagMatInvFlat_apply_castAdd]; simp
        rw [hright0, add_zero]
        refine Finset.sum_congr rfl fun l_sym _ => ?_
        rw [frameFlagMatInvFlat_apply_castAdd, Fin.addCases_left, frameFlatEquiv_castAdd]
        congr 1
        have hRM_eq : (R_opt fsp (pieceAt m s) g * pf.mfr.M) (eP.symm j₁) (Sum.inl l_sym.rev) =
            L_target pf g (Sum.inl k_rev.rev) (Sum.inl l_sym.rev) := by
          dsimp only [j₁]; rw [Equiv.symm_apply_apply]
          cases ho : pieceAt m s with
          | none =>
            dsimp only [R_opt, slotOutEquivOpt]
            rw [R_none_mul_M, Equiv.apply_symm_apply]
          | some i =>
            dsimp only [R_opt, slotOutEquivOpt]
            have h := (R_piece_mul_M_props fsp i g
              ((slotOutEquiv fsp i g).symm (Sum.inl k_rev.rev)) (Sum.inl l_sym.rev)).2
              (by rw [Equiv.apply_symm_apply]; rfl)
            rwa [Equiv.apply_symm_apply] at h
        exact hRM_eq
      rw [hsum_cast, Finset.mul_sum]
      -- Compare with RHS `g⁻¹ • ∑ l_sym, (hclearSym k_rev l_sym).choose * S_invZ l_sym t_sym`!
      have hrhs_coe : ((g⁻¹ • ∑ l_sym : Fin (2 * pf.m + 1),
          (hclearSym k_rev l_sym).choose *
            symFlagMatrixInt (2 * pf.m) (fun i j => ((flagMatZ pf v)⁻¹ i j : 𝓞 (EM spec.base pf.M))) l_sym t_sym :
          𝓞 (EM spec.base pf.M)) : EM spec.base pf.M) =
          ∑ l_sym : Fin (2 * pf.m + 1),
            (C_clear : EM spec.base pf.M) *
              (symPowMat (2 * pf.m) ((markMatEM spec pf.M).map g⁻¹.toRingHom) k_rev.rev l_sym.rev *
                (symFlagMatrixInvInt pf v l_sym t_sym : EM spec.base pf.M)) := by
        change g⁻¹ ((algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) (∑ l_sym : Fin (2 * pf.m + 1), _)) = _
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun l_sym _ => ?_
        rw [map_mul, map_mul]
        have hcl : g⁻¹ ((algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) (hclearSym k_rev l_sym).choose) =
            (C_clear : EM spec.base pf.M) *
              symPowMat (2 * pf.m) ((markMatEM spec pf.M).map g⁻¹.toRingHom) k_rev.rev l_sym.rev := by
          change g⁻¹ ((hclearSym k_rev l_sym).choose : EM spec.base pf.M) = _
          rw [(hclearSym k_rev l_sym).choose_spec, map_mul, map_natCast, ← symMatrix_eq_symPowMat_rev]
          congr 1
          have hsym_map : g⁻¹ (symMatrix (2 * pf.m) (markMatEM spec pf.M) k_rev l_sym) =
              symMatrix (2 * pf.m) ((markMatEM spec pf.M).map g⁻¹.toRingHom) k_rev l_sym :=
            symMatrix_map_ringHom (2 * pf.m) g⁻¹.toRingHom (markMatEM spec pf.M) k_rev l_sym
          exact hsym_map
        have hfix : g⁻¹ ((algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))
            (symFlagMatrixInt (2 * pf.m) (fun i j => ((flagMatZ pf v)⁻¹ i j : 𝓞 (EM spec.base pf.M))) l_sym t_sym)) =
            (symFlagMatrixInvInt pf v l_sym t_sym : EM spec.base pf.M) := by
          rw [← symFlagMatrixInvInt_eq_symFlagMatrixInt pf v]
          have h1 := congrArg (fun M => M l_sym t_sym) (symFlagMatrixInvInt_coe pf v)
          rw [Matrix.map_apply] at h1
          have hdetZ : IsUnit (flagMatZ pf v).det := by rw [flagMatZ_det]; exact isUnit_one
          have hFinv : ((flagMatZ pf v)⁻¹).map (Int.castRingHom (EM spec.base pf.M)) =
              ((flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)))⁻¹ := by
            have hmulZ : flagMatZ pf v * (flagMatZ pf v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdetZ
            have hmulE : (flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M)) *
                ((flagMatZ pf v)⁻¹).map (Int.castRingHom (EM spec.base pf.M)) = 1 := by
              simpa [map_mul, map_one] using congrArg (RingHom.mapMatrix (Int.castRingHom (EM spec.base pf.M))) hmulZ
            exact (Matrix.inv_eq_right_inv hmulE).symm
          rw [← hFinv] at h1
          change g⁻¹ ((algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) (symFlagMatrixInvInt pf v l_sym t_sym)) =
            (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) (symFlagMatrixInvInt pf v l_sym t_sym)
          rw [h1]
          refine (symMatrix_map_ringHom (2 * pf.m) g⁻¹.toRingHom _ l_sym t_sym).trans ?_
          congr 1
          apply Matrix.ext; intro i₁ j₁
          simp only [Matrix.map_apply, eq_intCast, map_intCast]
        rw [hcl, hfix, mul_assoc]
      exact hrhs_coe.symm)
  have hIndS := symLeadReq_indep fsp v hC hclearSym pieceAt m
  refine ⟨hbridge.1.mp hIndS, hbridge.2.1, fun hIndL u => ?_⟩
  refine hbridge.2.2 hIndS hIndL _ _ fun k_rev => ?_
  rw [frameFlagWeightsFlat_blockEquiv fsp v blk (Fin.cast (frameBlocks_rank_sym fsp).symm k_rev)]
  dsimp only [blk]
  rw [frameBlocks_flagWeights_sym fsp v k_rev]

/-- Exact match between `framePortalReqLead` at a scalar block `some h₀` and
`(reqOfProfile ... qScNat).scaleNat C_clear`! -/
theorem framePortal_reqLead_sc_bridge {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (h₀ : pf.pres.ιH) :
    let blk := pf.mfr.blockEquiv.symm (some h₀)
    let reqL := framePortalReqLead fsp a ha_int hclearR v pieceAt m blk
    let reqSc := (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h₀) m).scaleNat C_clear
    reqL.Indep ∧
    reqSc.Indep ∧
    totalOrder reqL = totalOrder (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h₀) m) ∧
    ∀ (hIndL : reqL.Indep) (hIndSc : reqSc.Indep) (u : ℝ),
      localColength reqL hIndL
          (fun j => u * frameFlagWeightsFlat fsp v (frameFlatBlockEquiv fsp blk j).1) =
        localColength reqSc hIndSc (fun _ => (0 : ℝ)) := by
  intro blk reqL reqSc
  have hbridge := localColength_cast_rank (frameBlocks_rank_sc fsp h₀).symm
    (framePortalScLeadEquiv fsp pieceAt m h₀) reqSc reqL
    (fun ⟨s, g⟩ => rfl)
    (fun ⟨s, g⟩ => by
      dsimp only [reqL, reqSc, framePortalReqLead, framePortalReqNew, reqGr, framePortalReqI,
        reqOfProfile, LocalReq.scaleNat]
      rw [framePortalScLeadEquiv_apply, Equiv.symm_apply_apply]
      cases ho : pieceAt m s with
      | none => rfl
      | some i =>
        dsimp only [Option.elim_some, slotOutEquivOpt]
        have hord := slotOutEquiv_order fsp i g ((slotOutEquiv fsp i g).symm (Sum.inr h₀))
        rw [Equiv.apply_symm_apply] at hord
        exact hord.symm)
    (fun ⟨s, g⟩ l => by
      dsimp only [reqL, reqSc, framePortalReqLead, LocalReq.scaleNat, reqOfProfile]
      rw [framePortalScLeadEquiv_apply, frameFlatBlockEquiv_sc fsp h₀]
      let eP := Fintype.equivFin pf.pres.ιP
      let j₁ := eP ((slotOutEquivOpt fsp (pieceAt m s) g).symm (Sum.inr h₀))
      obtain ⟨hrow_c, hZ_coe⟩ := framePortalReqNew_trailing_eq_const fsp a ha_ne ha_int hclearR v
        pieceAt m j₁ s g (Fin.natAdd (2 * pf.m + 1) (Fintype.equivFin pf.pres.ιH h₀))
      rw [hrow_c, mul_one]
      have hZ_eq : (∑ j₂ : Fin (Fintype.card pf.pres.ιP),
          (hclearR (pieceAt m s) g (eP.symm j₁) (eP.symm j₂)).choose *
            rowIntGr (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v) j₂
              (Fin.natAdd (Fintype.card pf.pres.ιP) (Fin.natAdd (2 * pf.m + 1) (Fintype.equivFin pf.pres.ιH h₀)))) =
          (C_clear : 𝓞 (EM spec.base pf.M)) := by
        apply RingOfIntegers.coe_injective
        change ((∑ j₂ : Fin (Fintype.card pf.pres.ιP),
          (hclearR (pieceAt m s) g (eP.symm j₁) (eP.symm j₂)).choose *
            rowIntGr (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v) j₂
              (Fin.natAdd (Fintype.card pf.pres.ιP) (Fin.natAdd (2 * pf.m + 1) (Fintype.equivFin pf.pres.ιH h₀))) :
            𝓞 (EM spec.base pf.M)) : EM spec.base pf.M) = _
        rw [hZ_coe]
        have hsum_nat :
            (∑ l : Fin (frameTotalRank pf),
              (R_opt fsp (pieceAt m s) g * pf.mfr.M) (eP.symm j₁) (frameFlatEquiv pf l) *
                (frameFlagMatInvFlat pf v l (Fin.natAdd (2 * pf.m + 1) (Fintype.equivFin pf.pres.ιH h₀)) : EM spec.base pf.M)) = 1 := by
          rw [Fin.sum_univ_add]
          have hleft0 : ∑ l_sym : Fin (2 * pf.m + 1),
              (R_opt fsp (pieceAt m s) g * pf.mfr.M) (eP.symm j₁)
                (frameFlatEquiv pf (Fin.castAdd (Fintype.card pf.pres.ιH) l_sym)) *
                (frameFlagMatInvFlat pf v (Fin.castAdd (Fintype.card pf.pres.ιH) l_sym)
                  (Fin.natAdd (2 * pf.m + 1) (Fintype.equivFin pf.pres.ιH h₀)) : EM spec.base pf.M) = 0 :=
            Finset.sum_eq_zero fun l_sym _ => by rw [frameFlagMatInvFlat_apply_natAdd]; simp
          rw [hleft0, zero_add]
          rw [Finset.sum_eq_single (Fintype.equivFin pf.pres.ιH h₀)]
          · rw [frameFlagMatInvFlat_apply_natAdd, Fin.addCases_right, ite_eq_left rfl,
              frameFlatEquiv_natAdd, Equiv.symm_apply_apply (Fintype.equivFin pf.pres.ιH)]
            have h1 : ((1 : 𝓞 (EM spec.base pf.M)) : EM spec.base pf.M) = 1 := map_one _
            rw [h1, mul_one]
            dsimp only [j₁]; rw [Equiv.symm_apply_apply eP]
            cases ho : pieceAt m s with
            | none =>
              dsimp only [R_opt, slotOutEquivOpt]
              rw [R_none_mul_M, Equiv.apply_symm_apply]
              simp [L_target]
            | some i =>
              dsimp only [R_opt, slotOutEquivOpt]
              have h := (R_piece_mul_M_props fsp i g
                ((slotOutEquiv fsp i g).symm (Sum.inr h₀)) (Sum.inr h₀)).2
                (by rw [Equiv.apply_symm_apply])
              rw [Equiv.apply_symm_apply] at h
              simpa [L_target] using h
          · intro l_sc _ hne
            rw [frameFlagMatInvFlat_apply_natAdd, Fin.addCases_right, ite_eq_right hne]
            have h0 : ((0 : 𝓞 (EM spec.base pf.M)) : EM spec.base pf.M) = 0 := map_zero _
            rw [h0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_nat, mul_one]; exact (map_natCast (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) C_clear).symm
      rw [hZ_eq, map_natCast])
  have hIndSc : reqSc.Indep := scaleNat_scalar_indep
    (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h₀) m)
    (reqOfProfile_indep (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h₀) m)
    (fun _ => rfl) hC
  refine ⟨hbridge.1.mp hIndSc, hIndSc, hbridge.2.1, fun hIndL hIndSc' u => ?_⟩
  refine hbridge.2.2 hIndSc' hIndL _ _ fun l => ?_
  rw [frameFlagWeightsFlat_blockEquiv fsp v blk (Fin.cast (frameBlocks_rank_sc fsp h₀).symm l)]
  dsimp only [blk]
  rw [frameBlocks_flagWeights_sc fsp v h₀, mul_zero]

/-- Injectivity of `(s, g) ↦ (s.val, Jets.emb v g⁻¹)` on `Fin (S_max + 1) × Gal(K/ℚ)`. -/
private lemma emb_inv_slot_injective {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (v : FinPlace K) (S_max : ℕ) :
    Function.Injective (fun sg : Fin (S_max + 1) × Gal(K / ℚ) =>
      ((sg.1.val, Jets.emb v sg.2⁻¹) : AlignedSlot v.resPrime K)) := by
  rintro ⟨s₁, g₁⟩ ⟨s₂, g₂⟩ h
  have hs : s₁ = s₂ := Fin.ext (congrArg Prod.fst h)
  have hg_emb : Jets.emb v g₁⁻¹ = Jets.emb v g₂⁻¹ := congrArg Prod.snd h
  have hg_symm : (g₁⁻¹).symm = (g₂⁻¹).symm := AlgEquiv.ext fun x => by
    have hx := RingHom.congr_fun hg_emb x
    exact v.embedding.injective ((algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).injective hx)
  have hg : g₁ = g₂ := by
    have h1 : g₁⁻¹ = g₂⁻¹ := by
      calc g₁⁻¹ = ((g₁⁻¹).symm).symm := rfl
        _ = ((g₂⁻¹).symm).symm := by rw [hg_symm]
        _ = g₂⁻¹ := rfl
    exact inv_injective h1
  exact Prod.ext hs hg

private lemma clearR_choose_congr {pf : PresentedFrame spec} {fsp : FrameSlotPartition pf}
    {a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)} {C_clear : ℕ}
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    {o₁ o₂ : Option (Fin fsp.N_part)} {g₁ g₂ : Gal(EM spec.base pf.M / ℚ)}
    (ho : o₁ = o₂) (hg : g₁ = g₂) (x y : pf.pres.ιP) :
    (hclearR o₁ g₁ x y).choose = (hclearR o₂ g₂ x y).choose := by
  subst ho; subst hg; rfl

/-- Helper: independence of `framePortalReqNew` (factored out to keep kernel checking instant). -/
private lemma framePortalReqNew_indep {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    (framePortalReqNew fsp a ha_int hclearR v pieceAt m).Indep := by
  let L_row := L_pkt_flat a ha_int
  let F_inv := frameFlagMatInvFlat pf v
  let reqNew := framePortalReqNew fsp a ha_int hclearR v pieceAt m
  have hcard_eq : Fintype.card pf.pres.ιP = frameTotalRank pf := pf.pres.hcard_eq
  have hC_ne : (C_clear : EM spec.base pf.M) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  let eP := Fintype.equivFin pf.pres.ιP
  let Y : (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) →
      Matrix (Fin (Fintype.card pf.pres.ιP)) (Fin (Fintype.card pf.pres.ιP)) (𝓞 (EM spec.base pf.M)) :=
    fun sg j₁ t =>
      ∑ j₂ : Fin (Fintype.card pf.pres.ιP),
        (hclearR (pieceAt m sg.1) sg.2 (eP.symm j₁) (eP.symm j₂)).choose *
          rowIntGr L_row F_inv j₂ (Fin.natAdd (Fintype.card pf.pres.ιP) (Fin.cast hcard_eq t))
  let reqNew' : LocalReq v.resPrime (EM spec.base pf.M)
      ((_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)))
      (Fintype.card pf.pres.ιP + Fintype.card pf.pres.ιP) :=
    { slot := reqNew.slot
      order := reqNew.order
      row := fun x c => reqNew.row x (Fin.cast (congrArg (Fintype.card pf.pres.ιP + ·) hcard_eq) c) }
  have hInd' : reqNew'.Indep :=
    localReq_indep_of_trailing_det_ne_zero
      (fun sg => (sg.1.val, Jets.emb v sg.2⁻¹)) (emb_inv_slot_injective v S_max) reqNew' (fun _ => rfl) Y
      (fun j₁ ⟨s, g⟩ t => by
        have hcast : Fin.cast (congrArg (Fintype.card pf.pres.ιP + ·) hcard_eq)
            (Fin.natAdd (Fintype.card pf.pres.ιP) t) =
            Fin.natAdd (Fintype.card pf.pres.ιP) (Fin.cast hcard_eq t) := Fin.ext rfl
        dsimp only [reqNew']; rw [hcast]
        exact (framePortalReqNew_trailing_eq_const fsp a ha_ne ha_int hclearR v pieceAt m j₁ s g
          (Fin.cast hcard_eq t)).1)
      (fun ⟨s, g⟩ => by
        have hY_map : (Y (s, g)).map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) =
            (C_clear : EM spec.base pf.M) •
              (((R_opt fsp (pieceAt m s) g * pf.mfr.M).submatrix eP.symm (frameFlatEquiv pf)) *
                (F_inv.map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)))).submatrix id (Fin.cast hcard_eq) := by
          apply Matrix.ext; intro j₁ t
          rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
          exact (framePortalReqNew_trailing_eq_const fsp a ha_ne ha_int hclearR v pieceAt m j₁ s g
            (Fin.cast hcard_eq t)).2
        have hdet_eq : ((Y (s, g)).det : EM spec.base pf.M) =
            ((Y (s, g)).map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))).det :=
          RingHom.map_det (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) (Y (s, g))
        rw [hdet_eq, hY_map, Matrix.det_smul, Fintype.card_fin]
        refine mul_ne_zero (pow_ne_zero _ hC_ne) ?_
        let e1 : Fin (Fintype.card pf.pres.ιP) ≃ Fin (frameTotalRank pf) := finCongr hcard_eq
        have hsub_eq : (((R_opt fsp (pieceAt m s) g * pf.mfr.M).submatrix eP.symm (frameFlatEquiv pf)) *
              (F_inv.map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)))).submatrix id (Fin.cast hcard_eq) =
            (((R_opt fsp (pieceAt m s) g * pf.mfr.M).submatrix eP.symm (frameFlatEquiv pf)).submatrix id e1) *
              ((F_inv.map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))).reindex e1.symm e1.symm) := by
          apply Matrix.ext; intro j₁ t
          simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.reindex_apply, Equiv.symm_symm]
          exact (Equiv.sum_comp e1 fun l => _).symm
        rw [hsub_eq, Matrix.det_mul, Matrix.det_reindex_self]
        have hFinv_det : (F_inv.map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))).det ≠ 0 := by
          have hmul : (frameFlagMatFlat pf v).map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) *
              F_inv.map (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M)) = 1 := by
            rw [← Matrix.map_mul, frameFlagMatFlat_mul_inv pf v]
            exact Matrix.map_one _ (map_zero _) (map_one _)
          intro h0
          have h1 := congrArg Matrix.det hmul
          rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
          exact zero_ne_one h1
        refine mul_ne_zero ?_ hFinv_det
        let eL : Fin (Fintype.card pf.pres.ιP) ≃ (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :=
          eP.symm.trans (slotOutEquivOpt fsp (pieceAt m s) g)
        let eR : Fin (Fintype.card pf.pres.ιP) ≃ (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) :=
          e1.trans (frameFlatEquiv pf)
        let A0 : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (EM spec.base pf.M) :=
          (R_opt fsp (pieceAt m s) g * pf.mfr.M).submatrix (slotOutEquivOpt fsp (pieceAt m s) g).symm id
        let πPerm : Equiv.Perm (Fin (Fintype.card pf.pres.ιP)) := eR.trans eL.symm
        have hA_sub : (((R_opt fsp (pieceAt m s) g * pf.mfr.M).submatrix eP.symm (frameFlatEquiv pf)).submatrix id e1) =
            (A0.reindex eL.symm eL.symm).submatrix id πPerm := by
          apply Matrix.ext; intro j₁ t
          simp only [A0, eL, eR, πPerm, Matrix.submatrix_apply, Matrix.reindex_apply, id_eq,
            Equiv.trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        rw [hA_sub]
        have hperm := Matrix.det_permute' πPerm (A0.reindex eL.symm eL.symm)
        have hdet_p : ((A0.reindex eL.symm eL.symm).submatrix id πPerm).det =
            (Equiv.Perm.sign πPerm : EM spec.base pf.M) * A0.det := by
          rw [← Matrix.det_reindex_self eL.symm A0]
          exact hperm
        rw [hdet_p]
        refine mul_ne_zero ?_ ?_
        · rcases Int.units_eq_one_or (Equiv.Perm.sign πPerm) with hs | hs
          · rw [hs, Units.val_one, Int.cast_one]; exact one_ne_zero
          · rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; exact neg_ne_zero.mpr one_ne_zero
        · cases ho : pieceAt m s with
          | none =>
            have hA0_eq : A0 = L_target pf g := by
              apply Matrix.ext; intro u w
              dsimp only [A0, Matrix.submatrix_apply, id_eq]
              rw [ho]; dsimp only [R_opt, slotOutEquivOpt]
              rw [R_none_mul_M, Equiv.apply_symm_apply]
            rw [hA0_eq, L_target_det]; exact one_ne_zero
          | some i =>
            have hA0_eq : A0 = (R_piece fsp i g * pf.mfr.M).submatrix (slotOutEquiv fsp i g).symm id := by
              dsimp only [A0]; rw [ho]; rfl
            rw [hA0_eq]
            exact R_piece_mul_M_det_ne_zero fsp i g)
  exact (localColength_cast_rank (congrArg (Fintype.card pf.pres.ιP + ·) hcard_eq)
    (Equiv.refl _) reqNew' reqNew (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)).1.mp hInd'

/-- Helper (Part A): `none` case of `framePortal_levelDet_props`. -/
private lemma framePortal_levelDet_none {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ}
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (s : Fin (S_max + 1)) (g : Gal(EM spec.base pf.M / ℚ))
    (idx : Fin (framePortalBTop fsp)) (ho : pieceAt m s = none) :
    let req_i := framePortalReqI fsp v pieceAt m
    let L_row := L_pkt_flat a ha_int
    let F_inv := frameFlagMatInvFlat pf v
    let M_chg := framePortalMChg fsp a hclearR v pieceAt m
    let S_idx := {x : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
      (reqGr req_i L_row F_inv).slot x = (s.val, Jets.emb v g⁻¹) ∧
      idx.1 + 1 ≤ (reqGr req_i L_row F_inv).order x}
    let Mi : Matrix S_idx S_idx (OC v.resPrime) := fun x y =>
      evOC (p := v.resPrime) (K := EM spec.base pf.M) s.val (Jets.emb v g⁻¹) (M_chg x.1 y.1)
    filteredRowDet Mi ≠ 0 ∧ (valDomainOC v.resPrime).val (filteredRowDet Mi) = 0 := by
  intro req_i L_row F_inv M_chg S_idx Mi
  have hslot_inj := emb_inv_slot_injective v S_max
  have hempty : IsEmpty S_idx := ⟨fun x => by
    have hx2 : x.1.2 = (s, g) := hslot_inj x.2.1
    have hord := x.2.2
    dsimp only [reqGr, req_i, framePortalReqI, reqOfProfile] at hord
    rw [hx2, ho] at hord
    simp at hord⟩
  have hdet1 : filteredRowDet Mi = 1 := @filteredRowDet_of_isEmpty _ _ _ _ hempty _ _ Mi
  rw [hdet1]
  exact ⟨one_ne_zero, (valDomainOC v.resPrime).val_one⟩

/-- Helper: nonvanishing of `R_l.det` at piece `i`, Galois element `g`, and level `idx`. -/
private lemma framePortal_hRl_ne {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (g : Gal(EM spec.base pf.M / ℚ)) (idx : Fin (framePortalBTop fsp)) (i : Fin fsp.N_part) :
    let S_l := {p : pf.pres.ιP // idx.1 + 1 ≤ fsp.qPktNat i g p}
    let R_l : Matrix S_l S_l (EM spec.base pf.M) := fun x y => R_piece fsp i g x.1 y.1
    R_l.det ≠ 0 := by
  intro S_l R_l
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  have hdetAt_ne : pf.mfr.detAt (eG g) (pieceMid fsp i) ((idx.1 + 1 : ℕ) : ℝ) ≠ 0 := by
    have hmem_Icc : idx.1 + 1 ∈ Finset.Icc 1 (framePortalBTop fsp) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    intro h0
    have hprod0 : ∏ b ∈ Finset.Icc 1 (framePortalBTop fsp),
        pf.mfr.detAt (eG g) (pieceMid fsp i) (b : ℝ) = 0 :=
      Finset.prod_eq_zero (f := fun b : ℕ => pf.mfr.detAt (eG g) (pieceMid fsp i) (b : ℝ)) hmem_Icc h0
    cases hco : fsp.coreOf i with
    | some c₀ =>
      rcases pf.mfr.hdetAt_prod_piece (framePortalBTop fsp) (framePortalBTop_ge_Z_max fsp)
          (eG g) (pieceMid fsp i) c₀ (pieceMid_inside_core fsp hco) with h1 | h1
      · exact pf.mfr.hD_piece_ne _ c₀ (h1.symm.trans hprod0)
      · exact pf.mfr.hD_piece_ne _ c₀ (neg_eq_zero.mp (h1.symm.trans hprod0))
    | none =>
      rcases pf.mfr.hdetAt_prod_outside (framePortalBTop fsp) (framePortalBTop_ge_Z_max fsp)
          (eG g) (pieceMid fsp i) (pieceMid_not_inside_core fsp hco) with h1 | h1
      · exact one_ne_zero (h1.symm.trans hprod0)
      · exact neg_ne_zero.mpr one_ne_zero (h1.symm.trans hprod0)
  rcases R_piece_level_det fsp i g (idx.1 + 1) (by omega) with h1 | h1
  · rw [h1]; exact hdetAt_ne
  · rw [h1]; exact neg_ne_zero.mpr hdetAt_ne

/-- Helper: equivalence between `S_idx` and `S_l` when `pieceAt m s = some i`. -/
private def framePortal_eS {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (s : Fin (S_max + 1)) (g : Gal(EM spec.base pf.M / ℚ))
    (idx : Fin (framePortalBTop fsp)) (i : Fin fsp.N_part) (ho : pieceAt m s = some i) :
    {x : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
      (reqGr (framePortalReqI fsp v pieceAt m) (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v)).slot x =
        (s.val, Jets.emb v g⁻¹) ∧
      idx.1 + 1 ≤ (reqGr (framePortalReqI fsp v pieceAt m) (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v)).order x} ≃
    {p : pf.pres.ιP // idx.1 + 1 ≤ fsp.qPktNat i g p} :=
  let eP := Fintype.equivFin pf.pres.ιP
  let hslot_inj := emb_inv_slot_injective v S_max
  { toFun := fun x => ⟨eP.symm x.1.1, by
      have hx2 : x.1.2 = (s, g) := hslot_inj x.2.1
      have hord := x.2.2
      dsimp only [reqGr, framePortalReqI, reqOfProfile] at hord
      rwa [hx2, ho, Option.elim_some] at hord⟩
    invFun := fun p => ⟨⟨eP p.1, (s, g)⟩, rfl, by
      dsimp only [reqGr, framePortalReqI, reqOfProfile]
      rw [ho, Option.elim_some, Equiv.symm_apply_apply]; exact p.2⟩
    left_inv := fun x => Subtype.ext (Sigma.ext (Equiv.apply_symm_apply eP x.1.1)
      (heq_of_eq (hslot_inj x.2.1).symm))
    right_inv := fun p => Subtype.ext (Equiv.symm_apply_apply eP p.1) }

/-- Helper: evaluating `framePortalMChg` on two entries with second coordinate `(s, g)`. -/
private lemma framePortalMChg_apply_eq {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    {C_clear : ℕ}
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (s : Fin (S_max + 1)) (g : Gal(EM spec.base pf.M / ℚ))
    (x y : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)))
    (hx : x.2 = (s, g)) (hy : y.2 = (s, g)) :
    framePortalMChg fsp a hclearR v pieceAt m x y =
      (fontaineModel v.resPrime).const (EM spec.base pf.M)
        (hclearR (pieceAt m s) g ((Fintype.equivFin pf.pres.ιP).symm x.1)
          ((Fintype.equivFin pf.pres.ιP).symm y.1)).choose := by
  rcases x with ⟨j₁, sg₁⟩
  rcases y with ⟨j₂, sg₂⟩
  dsimp only at hx hy ⊢
  subst hx; subst hy
  dsimp only [framePortalMChg]
  exact ite_eq_left rfl

/-- Helper: `Mi x y` equals `evOC` of `const (Z x y)` on `S_idx`. -/
private lemma framePortal_hM_eq {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ}
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (s : Fin (S_max + 1)) (g : Gal(EM spec.base pf.M / ℚ))
    (idx : Fin (framePortalBTop fsp))
    (x y : {x : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
      (reqGr (framePortalReqI fsp v pieceAt m) (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v)).slot x =
        (s.val, Jets.emb v g⁻¹) ∧
      idx.1 + 1 ≤ (reqGr (framePortalReqI fsp v pieceAt m) (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v)).order x}) :
    evOC (p := v.resPrime) (K := EM spec.base pf.M) s.val (Jets.emb v g⁻¹)
        (framePortalMChg fsp a hclearR v pieceAt m x.1 y.1) =
      evOC (p := v.resPrime) (K := EM spec.base pf.M) s.val (Jets.emb v g⁻¹)
        ((fontaineModel v.resPrime).const (EM spec.base pf.M)
          (hclearR (pieceAt m s) g ((Fintype.equivFin pf.pres.ιP).symm x.1.1)
            ((Fintype.equivFin pf.pres.ιP).symm y.1.1)).choose) :=
  congrArg (evOC (p := v.resPrime) (K := EM spec.base pf.M) s.val (Jets.emb v g⁻¹))
    (framePortalMChg_apply_eq fsp a hclearR v pieceAt m s g x.1 y.1
      (emb_inv_slot_injective v S_max x.2.1) (emb_inv_slot_injective v S_max y.2.1))

/-- Helper: entry formula for `Z x y` on `S_idx` in terms of `framePortal_eS` and `R_piece`. -/
private lemma framePortal_hZ_ent {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ}
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (s : Fin (S_max + 1)) (g : Gal(EM spec.base pf.M / ℚ))
    (idx : Fin (framePortalBTop fsp)) (i : Fin fsp.N_part) (ho : pieceAt m s = some i)
    (x y : {x : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
      (reqGr (framePortalReqI fsp v pieceAt m) (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v)).slot x =
        (s.val, Jets.emb v g⁻¹) ∧
      idx.1 + 1 ≤ (reqGr (framePortalReqI fsp v pieceAt m) (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v)).order x}) :
    ((hclearR (pieceAt m s) g ((Fintype.equivFin pf.pres.ιP).symm x.1.1)
        ((Fintype.equivFin pf.pres.ιP).symm y.1.1)).choose : EM spec.base pf.M) =
      (C_clear : EM spec.base pf.M) *
        (R_piece fsp i g (framePortal_eS fsp a ha_int v pieceAt m s g idx i ho x).1
            (framePortal_eS fsp a ha_int v pieceAt m s g idx i ho y).1 *
          (a (framePortal_eS fsp a ha_int v pieceAt m s g idx i ho y).1 : EM spec.base pf.M)⁻¹) := by
  have hs := (hclearR (pieceAt m s) g ((Fintype.equivFin pf.pres.ιP).symm x.1.1)
    ((Fintype.equivFin pf.pres.ιP).symm y.1.1)).choose_spec
  exact hs.trans (by rw [ho]; rfl)

/-- Helper (Part B): `some i` nonvanishing & raw norm-log formula of `framePortal_levelDet_props`. -/
private lemma framePortal_levelDet_some_raw {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (s : Fin (S_max + 1)) (g : Gal(EM spec.base pf.M / ℚ))
    (idx : Fin (framePortalBTop fsp)) (i : Fin fsp.N_part) (ho : pieceAt m s = some i) :
    let req_i := framePortalReqI fsp v pieceAt m
    let L_row := L_pkt_flat a ha_int
    let F_inv := frameFlagMatInvFlat pf v
    let M_chg := framePortalMChg fsp a hclearR v pieceAt m
    let S_idx := {x : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
      (reqGr req_i L_row F_inv).slot x = (s.val, Jets.emb v g⁻¹) ∧
      idx.1 + 1 ≤ (reqGr req_i L_row F_inv).order x}
    let Mi : Matrix S_idx S_idx (OC v.resPrime) := fun x y =>
      evOC (p := v.resPrime) (K := EM spec.base pf.M) s.val (Jets.emb v g⁻¹) (M_chg x.1 y.1)
    let S_l := {p : pf.pres.ιP // idx.1 + 1 ≤ fsp.qPktNat i g p}
    let R_l : Matrix S_l S_l (EM spec.base pf.M) := fun x y => R_piece fsp i g x.1 y.1
    filteredRowDet Mi ≠ 0 ∧
    (valDomainOC v.resPrime).val (filteredRowDet Mi) =
      -Real.log ‖Jets.emb v g⁻¹
        ((C_clear : EM spec.base pf.M) ^ Fintype.card S_l * R_l.det * ∏ y : S_l, (a y.1 : EM spec.base pf.M)⁻¹)‖ := by
  intro req_i L_row F_inv M_chg S_idx Mi S_l R_l
  exact filteredRowDet_diag_scaled_eval (s.val, Jets.emb v g⁻¹)
    (framePortal_eS fsp a ha_int v pieceAt m s g idx i ho) C_clear hC R_l
    (fun y : S_l => (a y.1 : EM spec.base pf.M)⁻¹)
    (fun x y : S_idx => (hclearR (pieceAt m s) g ((Fintype.equivFin pf.pres.ιP).symm x.1.1)
      ((Fintype.equivFin pf.pres.ιP).symm y.1.1)).choose)
    Mi
    (fun x y => framePortal_hM_eq fsp a ha_int hclearR v pieceAt m s g idx x y)
    (fun x y => framePortal_hZ_ent fsp a ha_int hclearR v pieceAt m s g idx i ho x y)
    (framePortal_hRl_ne fsp g idx i)
    (fun y => inv_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr (ha_ne y.1)))

/-- Helper (Part C): real log expansion for `framePortal_levelDet_props` (pure arithmetic, no `filteredRowDet`). -/
private lemma framePortal_levelDet_some_log {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (v : FinPlace (EM spec.base pf.M)) (g : Gal(EM spec.base pf.M / ℚ))
    (idx : Fin (framePortalBTop fsp)) (i : Fin fsp.N_part) :
    let S_l := {p : pf.pres.ιP // idx.1 + 1 ≤ fsp.qPktNat i g p}
    let R_l : Matrix S_l S_l (EM spec.base pf.M) := fun x y => R_piece fsp i g x.1 y.1;
    -Real.log ‖Jets.emb v g⁻¹
        ((C_clear : EM spec.base pf.M) ^ Fintype.card S_l * R_l.det * ∏ y : S_l, (a y.1 : EM spec.base pf.M)⁻¹)‖ =
      (valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
          (∑ p_idx : pf.pres.ιP, if idx.1 + 1 ≤ fsp.qPktNat i g p_idx then (1 : ℝ) else 0) +
        (-Real.log (v.abv (g (pf.mfr.detAt (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g)
          (pieceMid fsp i) ((idx.1 + 1 : ℕ) : ℝ))))) +
        ∑ p_idx : pf.pres.ιP,
          if idx.1 + 1 ≤ fsp.qPktNat i g p_idx then Real.log (v.abv (g (a p_idx : EM spec.base pf.M))) else 0 := by
  intro S_l R_l
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  have ha_coe_ne : ∀ p : pf.pres.ιP, (a p : EM spec.base pf.M) ≠ 0 := fun p =>
    RingOfIntegers.coe_ne_zero_iff.mpr (ha_ne p)
  have hC_ne : (C_clear : EM spec.base pf.M) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hdetAt_ne : pf.mfr.detAt (eG g) (pieceMid fsp i) ((idx.1 + 1 : ℕ) : ℝ) ≠ 0 := by
    have hmem_Icc : idx.1 + 1 ∈ Finset.Icc 1 (framePortalBTop fsp) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    intro h0
    have hprod0 : ∏ b ∈ Finset.Icc 1 (framePortalBTop fsp),
        pf.mfr.detAt (eG g) (pieceMid fsp i) (b : ℝ) = 0 :=
      Finset.prod_eq_zero (f := fun b : ℕ => pf.mfr.detAt (eG g) (pieceMid fsp i) (b : ℝ)) hmem_Icc h0
    cases hco : fsp.coreOf i with
    | some c₀ =>
      rcases pf.mfr.hdetAt_prod_piece (framePortalBTop fsp) (framePortalBTop_ge_Z_max fsp)
          (eG g) (pieceMid fsp i) c₀ (pieceMid_inside_core fsp hco) with h1 | h1
      · exact pf.mfr.hD_piece_ne _ c₀ (h1.symm.trans hprod0)
      · exact pf.mfr.hD_piece_ne _ c₀ (neg_eq_zero.mp (h1.symm.trans hprod0))
    | none =>
      rcases pf.mfr.hdetAt_prod_outside (framePortalBTop fsp) (framePortalBTop_ge_Z_max fsp)
          (eG g) (pieceMid fsp i) (pieceMid_not_inside_core fsp hco) with h1 | h1
      · exact one_ne_zero (h1.symm.trans hprod0)
      · exact neg_ne_zero.mpr one_ne_zero (h1.symm.trans hprod0)
  have hRl_abv : v.abv (g R_l.det) =
      v.abv (g (pf.mfr.detAt (eG g) (pieceMid fsp i) ((idx.1 + 1 : ℕ) : ℝ))) := by
    rcases R_piece_level_det fsp i g (idx.1 + 1) (by omega) with h1 | h1
    · rw [h1]
    · rw [h1, map_neg, map_neg_eq_map]
  have hRl_ne : R_l.det ≠ 0 := by
    rcases R_piece_level_det fsp i g (idx.1 + 1) (by omega) with h1 | h1
    · rw [h1]; exact hdetAt_ne
    · rw [h1]; exact neg_ne_zero.mpr hdetAt_ne
  let σ_E : EM spec.base pf.M →+* ℂ_[v.resPrime] :=
    (algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding
  have hσ_norm : ∀ x : EM spec.base pf.M, ‖σ_E x‖ = v.abv x := fun x => by
    dsimp only [σ_E]
    rw [RingHom.comp_apply, ← PadicComplex.coe_eq, PadicComplex.norm_extends v.resPrime.val,
      FinPlace.norm_embedding]
  have hemb_norm : ∀ x : EM spec.base pf.M, ‖Jets.emb v g⁻¹ x‖ = v.abv (g x) := fun x => by
    have h1 : Jets.emb v g⁻¹ x = σ_E (g x) := by
      change (algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]) (v.embedding ((g⁻¹)⁻¹ x)) = _
      rw [inv_inv]; rfl
    rw [h1, hσ_norm]
  rw [hemb_norm, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast,
    map_prod, map_prod]
  have hC_abv : v.abv (C_clear : EM spec.base pf.M) = ‖(C_clear : ℂ_[v.resPrime])‖ := by
    rw [← hσ_norm, map_natCast]
  have hC_pos : 0 < v.abv (C_clear : EM spec.base pf.M) := v.abv.pos_iff.mpr hC_ne
  have hRl_pos : 0 < v.abv (g R_l.det) :=
    v.abv.pos_iff.mpr (by intro h0; exact hRl_ne (g.injective (h0.trans (map_zero g).symm)))
  have ha_pos : ∀ y : S_l, 0 < v.abv (g (a y.1 : EM spec.base pf.M)) := fun y =>
    v.abv.pos_iff.mpr (by intro h0; exact ha_coe_ne y.1 (g.injective (h0.trans (map_zero g).symm)))
  have hprod_ne : (∏ y : S_l, v.abv (g (a y.1 : EM spec.base pf.M)⁻¹)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y _ => by rw [map_inv₀, map_inv₀]; exact (inv_pos.mpr (ha_pos y)).ne'
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ hC_pos.ne') hRl_pos.ne') hprod_ne,
    Real.log_mul (pow_ne_zero _ hC_pos.ne') hRl_pos.ne', Real.log_pow,
    Real.log_prod fun y _ => by rw [map_inv₀, map_inv₀]; exact (inv_pos.mpr (ha_pos y)).ne',
    hC_abv, hRl_abv, valDomainOC_natCast hC]
  have hcard_Sl : (Fintype.card S_l : ℝ) =
      ∑ p_idx : pf.pres.ιP, if idx.1 + 1 ≤ fsp.qPktNat i g p_idx then (1 : ℝ) else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p_idx _ => by split_ifs <;> simp
  have hprod_log : ∑ y : S_l, Real.log (v.abv (g (a y.1 : EM spec.base pf.M)⁻¹)) =
      -(∑ p_idx : pf.pres.ιP,
        if idx.1 + 1 ≤ fsp.qPktNat i g p_idx then Real.log (v.abv (g (a p_idx : EM spec.base pf.M))) else 0) := by
    have h1 : ∑ y : S_l, Real.log (v.abv (g (a y.1 : EM spec.base pf.M)⁻¹)) =
        ∑ y : S_l, -Real.log (v.abv (g (a y.1 : EM spec.base pf.M))) :=
      Finset.sum_congr rfl fun y _ => by rw [map_inv₀, map_inv₀, Real.log_inv]
    rw [h1, Finset.sum_neg_distrib]
    congr 1
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun p_idx : pf.pres.ιP => idx.1 + 1 ≤ fsp.qPktNat i g p_idx)
      (p := fun p_idx => idx.1 + 1 ≤ fsp.qPktNat i g p_idx)
      (fun _ => by simp) (fun p_idx => Real.log (v.abv (g (a p_idx : EM spec.base pf.M))))).symm
  rw [hcard_Sl, hprod_log]; ring

/-- Helper: exact evaluation and nonvanishing of the level `idx` filtered row determinant at `(m, s, g)`. -/
private lemma framePortal_levelDet_props {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (s : Fin (S_max + 1)) (g : Gal(EM spec.base pf.M / ℚ))
    (idx : Fin (framePortalBTop fsp)) :
    let req_i := framePortalReqI fsp v pieceAt m
    let L_row := L_pkt_flat a ha_int
    let F_inv := frameFlagMatInvFlat pf v
    let M_chg := framePortalMChg fsp a hclearR v pieceAt m
    let S_idx := {x : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
      (reqGr req_i L_row F_inv).slot x = (s.val, Jets.emb v g⁻¹) ∧
      idx.1 + 1 ≤ (reqGr req_i L_row F_inv).order x}
    let Mi : Matrix S_idx S_idx (OC v.resPrime) := fun x y =>
      evOC (p := v.resPrime) (K := EM spec.base pf.M) s.val (Jets.emb v g⁻¹) (M_chg x.1 y.1)
    filteredRowDet Mi ≠ 0 ∧
    (valDomainOC v.resPrime).val (filteredRowDet Mi) =
      (pieceAt m s).elim 0 fun i =>
        (valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
            (∑ p_idx : pf.pres.ιP, if idx.1 + 1 ≤ fsp.qPktNat i g p_idx then (1 : ℝ) else 0) +
          (-Real.log (v.abv (g (pf.mfr.detAt (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g)
            (pieceMid fsp i) ((idx.1 + 1 : ℕ) : ℝ))))) +
          ∑ p_idx : pf.pres.ιP,
            if idx.1 + 1 ≤ fsp.qPktNat i g p_idx then Real.log (v.abv (g (a p_idx : EM spec.base pf.M))) else 0 := by
  intro req_i L_row F_inv M_chg S_idx Mi
  cases ho : pieceAt m s with
  | none =>
    exact framePortal_levelDet_none fsp a ha_int hclearR v pieceAt m s g idx ho
  | some i =>
    have hraw := framePortal_levelDet_some_raw fsp a ha_ne ha_int hC hclearR v pieceAt m s g idx i ho
    exact ⟨hraw.1, hraw.2.trans (framePortal_levelDet_some_log fsp a ha_ne hC v g idx i)⟩

private lemma frameFlagMatInvFlat_eq_zero_of_ne_block (pf : PresentedFrame spec)
    (v : FinPlace (EM spec.base pf.M)) (l t : Fin (frameTotalRank pf))
    (hne : frameYBlock pf l ≠ frameYBlock pf t) :
    frameFlagMatInvFlat pf v l t = 0 := by
  refine Fin.addCases (motive := fun t => frameYBlock pf l ≠ frameYBlock pf t → frameFlagMatInvFlat pf v l t = 0)
    (fun t_sym hne' => by
      rw [frameFlagMatInvFlat_apply_castAdd]
      refine Fin.addCases (motive := fun l =>
        frameYBlock pf l ≠ frameYBlock pf (Fin.castAdd (Fintype.card pf.pres.ιH) t_sym) →
          Fin.addCases (motive := fun _ => 𝓞 (EM spec.base pf.M))
            (fun l_sym => symFlagMatrixInvInt pf v l_sym t_sym) (fun _ => 0) l = 0)
        (fun l_sym hne'' => absurd (by simp [frameYBlock_castAdd]) hne'')
        (fun _ _ => Fin.addCases_right _) l hne')
    (fun t_sc hne' => by
      rw [frameFlagMatInvFlat_apply_natAdd]
      refine Fin.addCases (motive := fun l =>
        frameYBlock pf l ≠ frameYBlock pf (Fin.natAdd (2 * pf.m + 1) t_sc) →
          Fin.addCases (motive := fun _ => 𝓞 (EM spec.base pf.M))
            (fun _ => 0) (fun l_sc => if l_sc = t_sc then 1 else 0) l = 0)
        (fun _ _ => Fin.addCases_left _)
        (fun l_sc hne'' => by
          have hne_sc : l_sc ≠ t_sc := fun h => by subst h; exact hne'' rfl
          rw [Fin.addCases_right, ite_eq_right hne_sc]) l hne') t hne

/-- Helper: upper-block vanishing of `framePortalReqNew` (factored out to keep `framePortal_triportal_hyps` tiny). -/
private lemma framePortalReqNew_upper {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ}
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    ∀ x (t : Fin (frameTotalRank pf)),
      framePortalReqBlock fsp pieceAt m x < frameYBlock pf t →
      (framePortalReqNew fsp a ha_int hclearR v pieceAt m).row x
        (Fin.natAdd (Fintype.card pf.pres.ιP) t) = 0 := by
  rintro ⟨j₁, ⟨s, g⟩⟩ t hlt
  obtain ⟨hrow_c, hZ_coe⟩ := framePortalReqNew_trailing_eq_const fsp a ha_ne ha_int hclearR v
    pieceAt m j₁ s g t
  rw [hrow_c]
  have hZ0 : (∑ j₂ : Fin (Fintype.card pf.pres.ιP),
      (hclearR (pieceAt m s) g ((Fintype.equivFin pf.pres.ιP).symm j₁)
        ((Fintype.equivFin pf.pres.ιP).symm j₂)).choose *
        rowIntGr (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v) j₂
          (Fin.natAdd (Fintype.card pf.pres.ιP) t)) = 0 := by
    apply RingOfIntegers.coe_injective
    change ((∑ j₂ : Fin (Fintype.card pf.pres.ιP),
      (hclearR (pieceAt m s) g ((Fintype.equivFin pf.pres.ιP).symm j₁)
        ((Fintype.equivFin pf.pres.ιP).symm j₂)).choose *
        rowIntGr (L_pkt_flat a ha_int) (frameFlagMatInvFlat pf v) j₂
          (Fin.natAdd (Fintype.card pf.pres.ιP) t) : 𝓞 (EM spec.base pf.M)) : EM spec.base pf.M) = (0 : EM spec.base pf.M)
    rw [hZ_coe]
    have h0 : ∑ l : Fin (frameTotalRank pf),
        (R_opt fsp (pieceAt m s) g * pf.mfr.M) ((Fintype.equivFin pf.pres.ιP).symm j₁)
          (frameFlatEquiv pf l) * (frameFlagMatInvFlat pf v l t : EM spec.base pf.M) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hbl : frameYBlock pf l = frameYBlock pf t
      · have hRM0 : (R_opt fsp (pieceAt m s) g * pf.mfr.M) ((Fintype.equivFin pf.pres.ιP).symm j₁)
            (frameFlatEquiv pf l) = 0 := by
          have hlt' : blockOfCoord pf.mfr.blockEquiv
              (slotOutEquivOpt fsp (pieceAt m s) g ((Fintype.equivFin pf.pres.ιP).symm j₁)) <
              blockOfCoord pf.mfr.blockEquiv (frameFlatEquiv pf l) := by
            change framePortalReqBlock fsp pieceAt m ⟨j₁, (s, g)⟩ < frameYBlock pf l
            rw [hbl]; exact hlt
          cases ho : pieceAt m s with
          | none =>
            dsimp only [R_opt]
            rw [R_none_mul_M]
            rw [ho] at hlt'; dsimp only [slotOutEquivOpt] at hlt'
            cases hx : slotOutEquivNone pf ((Fintype.equivFin pf.pres.ιP).symm j₁) with
            | inl kx =>
              cases hc : frameFlatEquiv pf l with
              | inl kc => rw [hx, hc] at hlt'; simp [blockOfCoord] at hlt'
              | inr hc' => simp [L_target]
            | inr hx' =>
              cases hc : frameFlatEquiv pf l with
              | inl kc => simp [L_target]
              | inr hc' =>
                rw [hx, hc] at hlt'
                have hne : hx' ≠ hc' := fun h => by subst h; simp [blockOfCoord] at hlt'
                simp [L_target, Matrix.one_apply_ne hne]
          | some i =>
            dsimp only [R_opt]
            rw [ho] at hlt'; dsimp only [slotOutEquivOpt] at hlt'
            exact (R_piece_mul_M_props fsp i g _ _).1 hlt'
        rw [hRM0, zero_mul]
      · have hF0 := frameFlagMatInvFlat_eq_zero_of_ne_block pf v l t hbl
        have h0_coe : ((0 : 𝓞 (EM spec.base pf.M)) : EM spec.base pf.M) = 0 := map_zero _
        rw [hF0, h0_coe, mul_zero]
    rw [h0, mul_zero]
  rw [hZ0, map_zero]

/-- Helper: filtration preservation (`hM_filt`) for `framePortalMChg`. -/
private lemma framePortal_hM_filt {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ}
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    let req_i := framePortalReqI fsp v pieceAt m
    let L_row := L_pkt_flat a ha_int
    let F_inv := frameFlagMatInvFlat pf v
    let M_chg := framePortalMChg fsp a hclearR v pieceAt m
    ∀ x y, M_chg x y ≠ 0 →
      (reqGr req_i L_row F_inv).slot y = (reqGr req_i L_row F_inv).slot x ∧
      (reqGr req_i L_row F_inv).order x ≤ (reqGr req_i L_row F_inv).order y := by
  intro req_i L_row F_inv M_chg x y hne
  dsimp only [M_chg, framePortalMChg] at hne
  have h2 : x.2 = y.2 := by by_contra h; rw [ite_eq_right h] at hne; exact hne rfl
  refine ⟨by dsimp only [reqGr, req_i, framePortalReqI, reqOfProfile]; rw [h2], ?_⟩
  dsimp only [reqGr, req_i, framePortalReqI, reqOfProfile]
  rw [← h2]
  cases ho : pieceAt m x.2.1 with
  | none => simp
  | some i =>
    dsimp only [Option.elim_some]
    rw [ite_eq_left h2] at hne
    have hz_ne : (hclearR (pieceAt m x.2.1) x.2.2
        ((Fintype.equivFin pf.pres.ιP).symm x.1) ((Fintype.equivFin pf.pres.ιP).symm y.1)).choose ≠ 0 :=
      fun h0 => hne (by rw [h0, map_zero])
    have hR_ne : R_piece fsp i x.2.2
        ((Fintype.equivFin pf.pres.ιP).symm x.1) ((Fintype.equivFin pf.pres.ιP).symm y.1) ≠ 0 := by
      intro hR0
      apply hz_ne
      apply RingOfIntegers.coe_injective
      have hs := (hclearR (pieceAt m x.2.1) x.2.2
        ((Fintype.equivFin pf.pres.ιP).symm x.1) ((Fintype.equivFin pf.pres.ιP).symm y.1)).choose_spec
      refine hs.trans ?_
      rw [ho]; dsimp only [R_opt]; rw [hR0, zero_mul, mul_zero]
      exact (map_zero (algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))).symm
    exact R_piece_filt fsp i x.2.2 _ _ hR_ne

/-- Helper: nonvanishing of level filtered determinants (`hdet_chg`) for `framePortal_triportal_hyps`. -/
private lemma framePortal_hdet_chg {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    let req_i := framePortalReqI fsp v pieceAt m
    let L_row := L_pkt_flat a ha_int
    let F_inv := frameFlagMatInvFlat pf v
    let S_chg := framePortalSChg pf v S_max
    let M_chg := framePortalMChg fsp a hclearR v pieceAt m
    ∀ τ ∈ S_chg, ∀ idx : Fin (framePortalBTop fsp),
      let S_idx := {x : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
        (reqGr req_i L_row F_inv).slot x = τ ∧ idx.1 + 1 ≤ (reqGr req_i L_row F_inv).order x}
      let Mi : Matrix S_idx S_idx (OC v.resPrime) := fun x y =>
        evOC (p := v.resPrime) (K := EM spec.base pf.M) τ.1 τ.2 (M_chg x.1 y.1)
      filteredRowDet Mi ≠ 0 := by
  intro req_i L_row F_inv S_chg M_chg τ hτ idx
  obtain ⟨⟨s, g⟩, _, hsg_eq⟩ := Finset.mem_image.mp hτ
  subst hsg_eq
  exact (framePortal_levelDet_props fsp a ha_ne ha_int hC hclearR v pieceAt m s g idx).1

/-- Helper: block-leading independence (`hIndLead`) for `framePortal_triportal_hyps`. -/
private lemma framePortal_hIndLead {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearSym : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C_clear : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) (blk : Fin (frameNumBlocks pf)) :
    (framePortalReqLead fsp a ha_int hclearR v pieceAt m blk).Indep := by
  cases hb : pf.mfr.blockEquiv blk with
  | none =>
    have hblk : blk = pf.mfr.blockEquiv.symm none := (Equiv.eq_symm_apply _).mpr hb
    subst hblk
    exact (framePortal_reqLead_sym_bridge fsp a ha_ne ha_int hC hclearSym hclearR v pieceAt m).1
  | some h₀ =>
    have hblk : blk = pf.mfr.blockEquiv.symm (some h₀) := (Equiv.eq_symm_apply _).mpr hb
    subst hblk
    exact (framePortal_reqLead_sc_bridge fsp a ha_ne ha_int hC hclearR v pieceAt m h₀).1

/-- Helper: conjuncts 1–9 of `framePortal_triportal_hyps`. -/
private lemma framePortal_triportal_hyps_left {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    let req_i := framePortalReqI fsp v pieceAt m
    let L_row := L_pkt_flat a ha_int
    let F_inv := frameFlagMatInvFlat pf v
    let reqNew := framePortalReqNew fsp a ha_int hclearR v pieceAt m
    let S_chg := framePortalSChg pf v S_max
    let M_chg := framePortalMChg fsp a hclearR v pieceAt m
    (∀ j, (req_i j).Indep) ∧
    (∀ j sg, (req_i j).row sg 0 = 1) ∧
    reqNew.Indep ∧
    reqNew.slot = (reqGr req_i L_row F_inv).slot ∧
    reqNew.order = (reqGr req_i L_row F_inv).order ∧
    (∀ x, (reqGr req_i L_row F_inv).slot x ∉ S_chg → reqNew.row x = (reqGr req_i L_row F_inv).row x) ∧
    (∀ x y, (reqGr req_i L_row F_inv).slot x ∈ S_chg → M_chg x y ≠ 0 →
      (reqGr req_i L_row F_inv).slot y = (reqGr req_i L_row F_inv).slot x ∧
      (reqGr req_i L_row F_inv).order x ≤ (reqGr req_i L_row F_inv).order y) ∧
    (∀ x, (reqGr req_i L_row F_inv).slot x ∈ S_chg → ∀ c,
      reqNew.row x c = ∑ y, M_chg x y * (reqGr req_i L_row F_inv).row y c) ∧
    (∀ τ ∈ S_chg, ∀ x, (reqGr req_i L_row F_inv).slot x = τ →
      (reqGr req_i L_row F_inv).order x ≤ framePortalBTop fsp) := by
  intro req_i L_row F_inv reqNew S_chg M_chg
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro j; exact reqOfProfile_indep (pf := pf) v pieceAt _ m
  · intro _ _; rfl
  · exact framePortalReqNew_indep fsp a ha_ne ha_int hC hclearR v pieceAt m
  · intro x hx; exfalso; exact hx (Finset.mem_image.mpr ⟨x.2, Finset.mem_univ _, rfl⟩)
  · intro x y _ hne; exact framePortal_hM_filt fsp a ha_int hclearR v pieceAt m x y hne
  · intro _ _ _; rfl
  · intro τ _ x _
    dsimp only [reqGr, req_i, framePortalReqI, reqOfProfile]
    cases ho : pieceAt m x.2.1 with
    | none => exact Nat.zero_le _
    | some i => exact framePortalBTop_ge_qPkt fsp i x.2.2 _

/-- **All Algebraic Hypotheses of `PortalOverlap.thm_B4_triportal` (`framePortal_triportal_hyps`):**
at EVERY finite place `v` and EVERY period piece `m`, the constructed portal objects
`(framePortalReqI, L_pkt_flat, frameFlagMatFlat, frameFlagMatInvFlat, framePortalReqNew,
framePortalSChg, framePortalMChg, framePortalBTop, framePortalReqBlock, framePortalReqLead)`
satisfy `hInd_i`, `hrow_i`, `hIndNew`, `hslotNew`, `hordNew`, `hotherNew`, `hM_filt`, `hM_row`,
`hD_chg`, `hdet_chg`, `hupper`, `hreqLead`, and `hIndLead`! -/
theorem framePortal_triportal_hyps {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearSym : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C_clear : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ}
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (m : Fin K_p) :
    let req_i := framePortalReqI fsp v pieceAt m
    let L_row := L_pkt_flat a ha_int
    let F_inv := frameFlagMatInvFlat pf v
    let reqNew := framePortalReqNew fsp a ha_int hclearR v pieceAt m
    let S_chg := framePortalSChg pf v S_max
    let M_chg := framePortalMChg fsp a hclearR v pieceAt m
    let reqBlock := framePortalReqBlock fsp pieceAt m
    let reqLead := framePortalReqLead fsp a ha_int hclearR v pieceAt m
    (∀ j, (req_i j).Indep) ∧
    (∀ j sg, (req_i j).row sg 0 = 1) ∧
    reqNew.Indep ∧
    reqNew.slot = (reqGr req_i L_row F_inv).slot ∧
    reqNew.order = (reqGr req_i L_row F_inv).order ∧
    (∀ x, (reqGr req_i L_row F_inv).slot x ∉ S_chg → reqNew.row x = (reqGr req_i L_row F_inv).row x) ∧
    (∀ x y, (reqGr req_i L_row F_inv).slot x ∈ S_chg → M_chg x y ≠ 0 →
      (reqGr req_i L_row F_inv).slot y = (reqGr req_i L_row F_inv).slot x ∧
      (reqGr req_i L_row F_inv).order x ≤ (reqGr req_i L_row F_inv).order y) ∧
    (∀ x, (reqGr req_i L_row F_inv).slot x ∈ S_chg → ∀ c,
      reqNew.row x c = ∑ y, M_chg x y * (reqGr req_i L_row F_inv).row y c) ∧
    (∀ τ ∈ S_chg, ∀ x, (reqGr req_i L_row F_inv).slot x = τ →
      (reqGr req_i L_row F_inv).order x ≤ framePortalBTop fsp) ∧
    (∀ τ ∈ S_chg, ∀ idx : Fin (framePortalBTop fsp),
      let S_idx := {x : (_ : Fin (Fintype.card pf.pres.ιP)) × (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
        (reqGr req_i L_row F_inv).slot x = τ ∧ idx.1 + 1 ≤ (reqGr req_i L_row F_inv).order x}
      let Mi : Matrix S_idx S_idx (OC v.resPrime) := fun x y =>
        evOC (p := v.resPrime) (K := EM spec.base pf.M) τ.1 τ.2 (M_chg x.1 y.1)
      filteredRowDet Mi ≠ 0) ∧
    (∀ x (t : Fin (frameTotalRank pf)), reqBlock x < frameYBlock pf t →
      reqNew.row x (Fin.natAdd (Fintype.card pf.pres.ιP) t) = 0) ∧
    (∀ (blk : Fin (frameNumBlocks pf)) x,
      (reqLead blk).slot x = reqNew.slot x.1 ∧
      (reqLead blk).order x = reqNew.order x.1 ∧
      ∀ l : Fin (frameBlocks fsp blk).rank,
        (reqLead blk).row x l =
          reqNew.row x.1 (Fin.natAdd (Fintype.card pf.pres.ιP) (frameFlatBlockEquiv fsp blk l).1)) ∧
    (∀ blk : Fin (frameNumBlocks pf), (reqLead blk).Indep) := by
  intro req_i L_row F_inv reqNew S_chg M_chg reqBlock reqLead
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    framePortal_triportal_hyps_left fsp a ha_ne ha_int hC hclearR v pieceAt m
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
    framePortal_hdet_chg fsp a ha_ne ha_int hC hclearR v pieceAt m,
    framePortalReqNew_upper fsp a ha_ne ha_int hclearR v pieceAt m,
    fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩,
    framePortal_hIndLead fsp a ha_ne ha_int hC hclearSym hclearR v pieceAt m⟩

/-- Exact `B_h` identity: for EVERY block `blk : Fin (frameNumBlocks pf)`,
`∑ m, (totalOrder (framePortalReqLead ... m blk) : ℝ) * (D_k m).len = pf.X.price (pf.mfr.blockEquiv blk)`! -/
theorem framePortal_B_h_eq {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearSym : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C_clear : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (hfold_len : ∀ f : Fin fsp.N_part → ℝ,
      ∑ m : Fin K_p, (D_k m).len * ∑ s : Fin (S_max + 1), (pieceAt m s).elim 0 f =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).len * f i)
    (blk : Fin (frameNumBlocks pf)) :
    ∑ m : Fin K_p,
        (totalOrder (framePortalReqLead fsp a ha_int hclearR v pieceAt m blk) : ℝ) * (D_k m).len =
      pf.X.price (pf.mfr.blockEquiv blk) := by
  have hgal_eq : Fintype.card Gal(EM spec.base pf.M / ℚ) = Fintype.card pf.F_data.G :=
    Fintype.card_congr (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram).toEquiv
  cases hb : pf.mfr.blockEquiv blk with
  | none =>
    have hblk : blk = pf.mfr.blockEquiv.symm none := (Equiv.eq_symm_apply _).mpr hb
    subst hblk
    change _ = pf.X.B_sym
    rw [pf.hX_B_sym]
    have htot_m : ∀ m : Fin K_p,
        (totalOrder (framePortalReqLead fsp a ha_int hclearR v pieceAt m (pf.mfr.blockEquiv.symm none)) : ℝ) =
          (Fintype.card pf.F_data.G : ℝ) * (symRank (2 * pf.m) : ℝ) * (2 * pf.m : ℝ) *
            ∑ s : Fin (S_max + 1), (pieceAt m s).elim (0 : ℝ) (fun i => (fsp.tNat i : ℝ)) := fun m => by
      rw [(framePortal_reqLead_sym_bridge fsp a ha_ne ha_int hC hclearSym hclearR v pieceAt m).2.1]
      unfold totalOrder symLeadReq
      dsimp only
      rw [Fintype.sum_prod_type_right, Nat.cast_sum]
      have hinner : ∀ g : Gal(EM spec.base pf.M / ℚ),
          ((∑ sk : Fin (S_max + 1) × Fin (2 * pf.m + 1),
              (pieceAt m sk.1).elim 0 fun i =>
                pf.m * (2 * fsp.tNat i - fsp.aNat i) + (2 * pf.m - sk.2.val) * fsp.aNat i : ℕ) : ℝ) =
            (symRank (2 * pf.m) : ℝ) * (2 * pf.m : ℝ) *
              ∑ s : Fin (S_max + 1), (pieceAt m s).elim (0 : ℝ) (fun i => (fsp.tNat i : ℝ)) := fun _ => by
        rw [Fintype.sum_prod_type, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        cases hEq : pieceAt m s with
        | none => simp [hEq]
        | some i =>
          dsimp only [Option.elim_some]
          rw [Nat.cast_sum]
          have hsub : ((2 * fsp.tNat i - fsp.aNat i : ℕ) : ℝ) = 2 * (fsp.tNat i : ℝ) - (fsp.aNat i : ℝ) := by
            rw [Nat.cast_sub (fsp.haNat_le_2t i)]; push_cast; rfl
          have hsum_k : (∑ k_idx : Fin (2 * pf.m + 1), ((2 * pf.m - k_idx.val : ℕ) : ℝ)) =
              (2 * pf.m + 1 : ℝ) * (pf.m : ℝ) := by
            have hrev : (∑ k_idx : Fin (2 * pf.m + 1), ((2 * pf.m - k_idx.val : ℕ) : ℝ)) =
                ∑ k_idx : Fin (2 * pf.m + 1), (k_idx.val : ℝ) := by
              rw [← Equiv.sum_comp Fin.revPerm]
              refine Finset.sum_congr rfl fun k_idx _ => ?_
              rw [Fin.revPerm_apply, Fin.val_rev]
              have hk := k_idx.isLt
              congr 1; omega
            have hrange : (∑ k_idx : Fin (2 * pf.m + 1), k_idx.val) =
                ∑ r ∈ Finset.range (2 * pf.m + 1), r :=
              Fin.sum_univ_eq_sum_range id (2 * pf.m + 1)
            rw [hrev, ← Nat.cast_sum, hrange, Finset.sum_range_id]
            have hdiv : (2 * pf.m + 1) * (2 * pf.m) / 2 = (2 * pf.m + 1) * pf.m := by
              have h1 : (2 * pf.m + 1) * (2 * pf.m) = ((2 * pf.m + 1) * pf.m) * 2 := by ring
              rw [h1, Nat.mul_div_cancel _ (by decide : 0 < 2)]
            have hsub1 : 2 * pf.m + 1 - 1 = 2 * pf.m := by omega
            rw [hsub1, hdiv]; push_cast; ring
          have hterm : ∀ k_idx : Fin (2 * pf.m + 1),
              (((pieceAt m s).elim 0 fun i =>
                  pf.m * (2 * fsp.tNat i - fsp.aNat i) + (2 * pf.m - k_idx.val) * fsp.aNat i : ℕ) : ℝ) =
                (pf.m : ℝ) * (2 * (fsp.tNat i : ℝ) - (fsp.aNat i : ℝ)) +
                  ((2 * pf.m - k_idx.val : ℕ) : ℝ) * (fsp.aNat i : ℝ) := fun k_idx => by
            rw [hEq]; dsimp only [Option.elim_some]; push_cast [hsub]; ring
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_mul, hsum_k]
          unfold symRank; push_cast; ring
      rw [Finset.sum_congr rfl fun g _ => hinner g]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hgal_eq]
      ring
    simp_rw [htot_m]
    have hpull : (∑ m : Fin K_p,
        ((Fintype.card pf.F_data.G : ℝ) * (symRank (2 * pf.m) : ℝ) * (2 * pf.m : ℝ) *
          ∑ s : Fin (S_max + 1), (pieceAt m s).elim (0 : ℝ) (fun i => (fsp.tNat i : ℝ))) * (D_k m).len) =
        (Fintype.card pf.F_data.G : ℝ) * (symRank (2 * pf.m) : ℝ) * (2 * pf.m : ℝ) *
          ∑ m : Fin K_p, (D_k m).len *
            ∑ s : Fin (S_max + 1), (pieceAt m s).elim (0 : ℝ) (fun i => (fsp.tNat i : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hpull, hfold_len (fun i => (fsp.tNat i : ℝ))]
    congr 1
    -- Show `∑ i, (fsp.part.piece i).len * tNat i = (B_int (traceStep ...)).re`!
    have hstep_eq : (fun u : ℝ => (SymPresentationResult.traceStep pf.q.core pf.q.trace u : ℂ)) =
        fun u : ℝ => ∑ i : Fin fsp.N_part,
          Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.tNat i : ℂ)) u := by
      ext u
      have ht_tr : (SymPresentationResult.traceStep pf.q.core pf.q.trace u : ℂ) = ((pf.q.t u : ℝ) : ℂ) := by
        congr 1; exact congrFun pf.q.trace_eq u
      rw [ht_tr]
      by_cases hex : ∃ i : Fin fsp.N_part, u ∈ (fsp.part.piece i : Set ℝ)
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [fsp.ht_on i₀ u hi₀, Finset.sum_eq_single i₀]
        · rw [Set.indicator_of_mem hi₀]; simp
        · intro i _ hne
          rw [Set.indicator_of_notMem (Set.disjoint_left.mp (fsp.part.disjoint_coe hne.symm) hi₀)]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · push Not at hex
        rw [fsp.ht_out u hex, Nat.cast_zero, Complex.ofReal_zero]
        symm
        exact Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hex i) _
    rw [hstep_eq]
    have hB_sum : ∀ S : Finset (Fin fsp.N_part),
        (B_int (fun u : ℝ => ∑ i ∈ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.tNat i : ℂ)) u)).re =
          ∑ i ∈ S, (fsp.part.piece i).len * (fsp.tNat i : ℝ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, B_int, zero_div, MeasureTheory.integral_zero, Complex.zero_re]
      | insert i₀ S hi₀ ih =>
        have hfn : (fun u : ℝ => ∑ i ∈ insert i₀ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.tNat i : ℂ)) u) =
            (fun u : ℝ => Set.indicator (fsp.part.piece i₀ : Set ℝ) (fun _ => (fsp.tNat i₀ : ℂ)) u +
              ∑ i ∈ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.tNat i : ℂ)) u) := by
          ext u; exact Finset.sum_insert hi₀
        have hsp1 : IsStepProfile (fun u : ℝ => Set.indicator (fsp.part.piece i₀ : Set ℝ) (fun _ => (fsp.tNat i₀ : ℂ)) u) :=
          Band.coe_eq (fsp.part.piece i₀) ▸
            IsStepProfile.indicator_Ico (fsp.part.piece i₀).pos (fsp.part.piece i₀).lt (fsp.tNat i₀ : ℂ)
        have hsp2 : IsStepProfile (fun u : ℝ => ∑ i ∈ S, Set.indicator (fsp.part.piece i : Set ℝ) (fun _ => (fsp.tNat i : ℂ)) u) :=
          IsStepProfile.finset_sum S fun i _ =>
            Band.coe_eq (fsp.part.piece i) ▸
              IsStepProfile.indicator_Ico (fsp.part.piece i).pos (fsp.part.piece i).lt (fsp.tNat i : ℂ)
        rw [hfn, ← H_mellin_zero, H_mellin_add hsp1 hsp2 0, H_mellin_zero, H_mellin_zero,
          Complex.add_re, ih, Finset.sum_insert hi₀]
        congr 1
        rw [← H_mellin_zero, Band.coe_eq, H_mellin_indicator_Ico (fsp.part.piece i₀).pos (fsp.part.piece i₀).lt _ 0]
        simp only [↓reduceIte, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
          Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero]
        unfold Band.len; ring
    exact (hB_sum Finset.univ).symm
  | some h₀ =>
    have hblk : blk = pf.mfr.blockEquiv.symm (some h₀) := (Equiv.eq_symm_apply _).mpr hb
    subst hblk
    change _ = pf.X.B_sc h₀
    rw [pf.hX_B_sc h₀]
    have htot_m : ∀ m : Fin K_p,
        (totalOrder (framePortalReqLead fsp a ha_int hclearR v pieceAt m (pf.mfr.blockEquiv.symm (some h₀))) : ℝ) =
          ∑ s : Fin (S_max + 1), (pieceAt m s).elim (0 : ℝ) (fun i => ∑ g : Gal(EM spec.base pf.M / ℚ), (fsp.qScNat i g h₀ : ℝ)) := fun m => by
      rw [(framePortal_reqLead_sc_bridge fsp a ha_ne ha_int hC hclearR v pieceAt m h₀).2.2.1]
      unfold totalOrder reqOfProfile
      dsimp only
      rw [Fintype.sum_prod_type, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      cases hEq : pieceAt m s with
      | none => simp [hEq]
      | some i => simp [hEq]
    have hsum_fold :
        (∑ m : Fin K_p,
          (totalOrder (framePortalReqLead fsp a ha_int hclearR v pieceAt m (pf.mfr.blockEquiv.symm (some h₀))) : ℝ) * (D_k m).len) =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).len * ∑ g : Gal(EM spec.base pf.M / ℚ), (fsp.qScNat i g h₀ : ℝ) := by
      simp_rw [htot_m]
      rw [← hfold_len (fun i => ∑ g : Gal(EM spec.base pf.M / ℚ), (fsp.qScNat i g h₀ : ℝ))]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsum_fold, B_slot_eq_sum_len fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
      (pf.pres.q_sc h₀) (fun i g => (fsp.qScNat i g h₀ : ℝ)) fsp.hdisj
      (fun i g u hu => fsp.hqSc_on i g h₀ u hu) (fun g u hu => fsp.hqSc_out g h₀ u hu)]

/-- Local arithmetic multiplier term `D_mult_arith fsp a v` at a finite place `v` (independent of `C_clear`). -/
def D_mult_arith {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (v : FinPlace (EM spec.base pf.M)) : ℝ :=
  ∑ i : Fin fsp.N_part, (fsp.part.piece i).width *
    ∑ g : Gal(EM spec.base pf.M / ℚ),
      ((match fsp.coreOf i with
        | some c₀ => -Real.log (v.abv (g (pf.mfr.D_piece (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) c₀)))
        | none => 0) +
       ∑ p_idx : pf.pres.ιP, (fsp.qPktNat i g p_idx : ℝ) * Real.log (v.abv (g (a p_idx : EM spec.base pf.M))))

/-- Exact evaluation of the portal `D_mult_v` term from `PortalOverlap.thm_B4_triportal`:
it equals the `C_clear` shift PLUS `D_mult_arith fsp a v`! -/
theorem framePortal_D_mult_v_eq {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M)) (ha_ne : ∀ j, a j ≠ 0)
    (ha_int : ∀ j col, ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (a j : EM spec.base pf.M) * pf.frame.rows j col)
    {C_clear : ℕ} (hC : 0 < C_clear)
    (hclearR : ∀ (o : Option (Fin fsp.N_part)) (g : Gal(EM spec.base pf.M / ℚ)) (x y : pf.pres.ιP),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) =
        (C_clear : EM spec.base pf.M) * (R_opt fsp o g x y * (a y : EM spec.base pf.M)⁻¹))
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (hfold_width : ∀ f : Fin fsp.N_part → ℝ,
      ∑ m : Fin K_p, (D_k m).width *
          ∑ s : Fin (S_max + 1), ((v.resPrime.val : ℝ) ^ s.val)⁻¹ * (pieceAt m s).elim 0 f =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).width * f i) :
    let req_i (m : Fin K_p) := framePortalReqI fsp v pieceAt m
    let L_row := L_pkt_flat a ha_int
    let F_inv := frameFlagMatInvFlat pf v
    let S_chg := framePortalSChg pf v S_max
    let M_chg (m : Fin K_p) := framePortalMChg fsp a hclearR v pieceAt m
    (∑ m : Fin K_p, (D_k m).width *
      ∑ τ ∈ S_chg, ((v.resPrime.val : ℝ) ^ τ.1)⁻¹ *
        ∑ idx : Fin (framePortalBTop fsp),
          (valDomainOC v.resPrime).val
            (filteredRowDet (fun x y : {x : (_ : Fin (Fintype.card pf.pres.ιP)) ×
                (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
                (reqGr (req_i m) L_row F_inv).slot x = τ ∧
                idx.1 + 1 ≤ (reqGr (req_i m) L_row F_inv).order x} =>
              evOC (p := v.resPrime) (K := EM spec.base pf.M) τ.1 τ.2 (M_chg m x.1 y.1)))) =
      (valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
        (∑ i : Fin fsp.N_part, (fsp.part.piece i).width *
          ∑ g : Gal(EM spec.base pf.M / ℚ), ∑ p_idx : pf.pres.ιP, (fsp.qPktNat i g p_idx : ℝ)) +
      D_mult_arith fsp a v := by
  intro req_i L_row F_inv S_chg M_chg
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  have hslot_inj := emb_inv_slot_injective v S_max
  -- Evaluate the inner sum over `idx : Fin (framePortalBTop fsp)` at each `(m, s, g)`!
  have hterm_sg : ∀ (m : Fin K_p) (s : Fin (S_max + 1)) (g : Gal(EM spec.base pf.M / ℚ)),
      (∑ idx : Fin (framePortalBTop fsp),
        (valDomainOC v.resPrime).val
          (filteredRowDet (fun x y : {x : (_ : Fin (Fintype.card pf.pres.ιP)) ×
              (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
              (reqGr (req_i m) L_row F_inv).slot x = (s.val, Jets.emb v g⁻¹) ∧
              idx.1 + 1 ≤ (reqGr (req_i m) L_row F_inv).order x} =>
            evOC (p := v.resPrime) (K := EM spec.base pf.M) s.val (Jets.emb v g⁻¹) (M_chg m x.1 y.1)))) =
      (pieceAt m s).elim 0 fun i =>
        (valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
            (∑ p_idx : pf.pres.ιP, (fsp.qPktNat i g p_idx : ℝ)) +
          ((match fsp.coreOf i with
            | some c₀ => -Real.log (v.abv (g (pf.mfr.D_piece (eG g) c₀)))
            | none => 0) +
           ∑ p_idx : pf.pres.ιP, (fsp.qPktNat i g p_idx : ℝ) * Real.log (v.abv (g (a p_idx : EM spec.base pf.M)))) := by
    intro m s g
    have hidx_all : ∀ idx : Fin (framePortalBTop fsp),
        (valDomainOC v.resPrime).val
          (filteredRowDet (fun x y : {x : (_ : Fin (Fintype.card pf.pres.ιP)) ×
              (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
              (reqGr (req_i m) L_row F_inv).slot x = (s.val, Jets.emb v g⁻¹) ∧
              idx.1 + 1 ≤ (reqGr (req_i m) L_row F_inv).order x} =>
            evOC (p := v.resPrime) (K := EM spec.base pf.M) s.val (Jets.emb v g⁻¹) (M_chg m x.1 y.1))) =
        (pieceAt m s).elim 0 fun i =>
          (valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
              (∑ p_idx : pf.pres.ιP, if idx.1 + 1 ≤ fsp.qPktNat i g p_idx then (1 : ℝ) else 0) +
            (-Real.log (v.abv (g (pf.mfr.detAt (eG g) (pieceMid fsp i) ((idx.1 + 1 : ℕ) : ℝ))))) +
            ∑ p_idx : pf.pres.ιP,
              if idx.1 + 1 ≤ fsp.qPktNat i g p_idx then Real.log (v.abv (g (a p_idx : EM spec.base pf.M))) else 0 :=
      fun idx => (framePortal_levelDet_props fsp a ha_ne ha_int hC hclearR v pieceAt m s g idx).2
    simp_rw [hidx_all]
    cases ho : pieceAt m s with
    | none => simp
    | some i =>
      dsimp only [Option.elim_some]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      -- Sum each of the 3 parts over `idx : Fin (framePortalBTop fsp)`!
      have hpart1 : (∑ idx : Fin (framePortalBTop fsp),
          ∑ p_idx : pf.pres.ιP, if idx.1 + 1 ≤ fsp.qPktNat i g p_idx then (1 : ℝ) else 0) =
          ∑ p_idx : pf.pres.ιP, (fsp.qPktNat i g p_idx : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p_idx _ => ?_
        have hle := framePortalBTop_ge_qPkt fsp i g p_idx
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        have hbij : (Finset.univ.filter fun idx : Fin (framePortalBTop fsp) => idx.1 + 1 ≤ fsp.qPktNat i g p_idx).card =
            (Finset.range (fsp.qPktNat i g p_idx)).card :=
          Finset.card_bij (fun idx _ => idx.1)
            (fun idx hidx => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hidx).2; omega))
            (fun _ _ _ _ h => Fin.ext h)
            (fun r hr => ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hle⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hr; omega⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have hpart2 : (∑ idx : Fin (framePortalBTop fsp),
          -Real.log (v.abv (g (pf.mfr.detAt (eG g) (pieceMid fsp i) ((idx.1 + 1 : ℕ) : ℝ))))) =
          match fsp.coreOf i with
          | some c₀ => -Real.log (v.abv (g (pf.mfr.D_piece (eG g) c₀)))
          | none => 0 := by
        rw [Finset.sum_neg_distrib]
        have hbij_prod :
            (∏ idx : Fin (framePortalBTop fsp),
              pf.mfr.detAt (eG g) (pieceMid fsp i) ((idx.1 + 1 : ℕ) : ℝ)) =
            ∏ b ∈ Finset.Icc 1 (framePortalBTop fsp), pf.mfr.detAt (eG g) (pieceMid fsp i) (b : ℝ) :=
          Finset.prod_bij (fun idx _ => idx.1 + 1)
            (fun idx _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun _ _ _ _ h => Fin.ext (by omega))
            (fun b hb => ⟨⟨b - 1, by have := Finset.mem_Icc.mp hb; omega⟩, Finset.mem_univ _, by
              have := Finset.mem_Icc.mp hb; dsimp only; omega⟩)
            (fun _ _ => rfl)
        have hdet_ne_each : ∀ idx : Fin (framePortalBTop fsp),
            v.abv (g (pf.mfr.detAt (eG g) (pieceMid fsp i) ((idx.1 + 1 : ℕ) : ℝ))) ≠ 0 := by
          intro idx h0
          have hd0 : pf.mfr.detAt (eG g) (pieceMid fsp i) ((idx.1 + 1 : ℕ) : ℝ) = 0 :=
            g.injective ((v.abv.eq_zero.mp h0).trans (map_zero g).symm)
          have hmem_Icc : idx.1 + 1 ∈ Finset.Icc (1 : ℕ) (framePortalBTop fsp) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hprod0 : ∏ b ∈ Finset.Icc (1 : ℕ) (framePortalBTop fsp),
              pf.mfr.detAt (eG g) (pieceMid fsp i) (b : ℝ) = 0 :=
            Finset.prod_eq_zero (f := fun b : ℕ => pf.mfr.detAt (eG g) (pieceMid fsp i) (b : ℝ)) hmem_Icc hd0
          cases hco : fsp.coreOf i with
          | some c₀ =>
            rcases pf.mfr.hdetAt_prod_piece (framePortalBTop fsp) (framePortalBTop_ge_Z_max fsp)
                (eG g) (pieceMid fsp i) c₀ (pieceMid_inside_core fsp hco) with h1 | h1
            · exact pf.mfr.hD_piece_ne _ c₀ (h1.symm.trans hprod0)
            · exact pf.mfr.hD_piece_ne _ c₀ (neg_eq_zero.mp (h1.symm.trans hprod0))
          | none =>
            rcases pf.mfr.hdetAt_prod_outside (framePortalBTop fsp) (framePortalBTop_ge_Z_max fsp)
                (eG g) (pieceMid fsp i) (pieceMid_not_inside_core fsp hco) with h1 | h1
            · exact one_ne_zero (h1.symm.trans hprod0)
            · exact neg_ne_zero.mpr one_ne_zero (h1.symm.trans hprod0)
        rw [← Real.log_prod fun idx _ => hdet_ne_each idx, ← map_prod, ← map_prod, hbij_prod]
        cases hco : fsp.coreOf i with
        | some c₀ =>
          rcases pf.mfr.hdetAt_prod_piece (framePortalBTop fsp) (framePortalBTop_ge_Z_max fsp)
              (eG g) (pieceMid fsp i) c₀ (pieceMid_inside_core fsp hco) with h1 | h1
          · rw [h1]
          · rw [h1, map_neg, map_neg_eq_map]
        | none =>
          rcases pf.mfr.hdetAt_prod_outside (framePortalBTop fsp) (framePortalBTop_ge_Z_max fsp)
              (eG g) (pieceMid fsp i) (pieceMid_not_inside_core fsp hco) with h1 | h1
          · rw [h1, map_one, map_one, Real.log_one, neg_zero]
          · rw [h1, map_neg, map_one, map_neg_eq_map, map_one, Real.log_one, neg_zero]
      have hpart3 : (∑ idx : Fin (framePortalBTop fsp),
          ∑ p_idx : pf.pres.ιP,
            if idx.1 + 1 ≤ fsp.qPktNat i g p_idx then Real.log (v.abv (g (a p_idx : EM spec.base pf.M))) else 0) =
          ∑ p_idx : pf.pres.ιP, (fsp.qPktNat i g p_idx : ℝ) * Real.log (v.abv (g (a p_idx : EM spec.base pf.M))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p_idx _ => ?_
        have hle := framePortalBTop_ge_qPkt fsp i g p_idx
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hbij : (Finset.univ.filter fun idx : Fin (framePortalBTop fsp) => idx.1 + 1 ≤ fsp.qPktNat i g p_idx).card =
            (Finset.range (fsp.qPktNat i g p_idx)).card :=
          Finset.card_bij (fun idx _ => idx.1)
            (fun idx hidx => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hidx).2; omega))
            (fun _ _ _ _ h => Fin.ext h)
            (fun r hr => ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hle⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hr; omega⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      rw [hpart1, hpart2, hpart3]; ring
  -- Reindex `∑ τ ∈ S_chg` to `∑ s, ∑ g` via `Finset.sum_image` + `hslot_inj`, then apply `hfold_width`!
  have hsum_S : ∀ m : Fin K_p,
      (∑ τ ∈ S_chg, ((v.resPrime.val : ℝ) ^ τ.1)⁻¹ *
        ∑ idx : Fin (framePortalBTop fsp),
          (valDomainOC v.resPrime).val
            (filteredRowDet (fun x y : {x : (_ : Fin (Fintype.card pf.pres.ιP)) ×
                (Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ)) //
                (reqGr (req_i m) L_row F_inv).slot x = τ ∧
                idx.1 + 1 ≤ (reqGr (req_i m) L_row F_inv).order x} =>
              evOC (p := v.resPrime) (K := EM spec.base pf.M) τ.1 τ.2 (M_chg m x.1 y.1)))) =
      ∑ s : Fin (S_max + 1), ((v.resPrime.val : ℝ) ^ s.val)⁻¹ *
        (pieceAt m s).elim 0 fun i =>
          ∑ g : Gal(EM spec.base pf.M / ℚ),
            ((valDomainOC v.resPrime).val (C_clear : OC v.resPrime) *
                (∑ p_idx : pf.pres.ιP, (fsp.qPktNat i g p_idx : ℝ)) +
              ((match fsp.coreOf i with
                | some c₀ => -Real.log (v.abv (g (pf.mfr.D_piece (eG g) c₀)))
                | none => 0) +
               ∑ p_idx : pf.pres.ιP, (fsp.qPktNat i g p_idx : ℝ) * Real.log (v.abv (g (a p_idx : EM spec.base pf.M))))) := fun m => by
    dsimp only [S_chg, framePortalSChg]
    rw [Finset.sum_image (fun x _ y _ h => hslot_inj h), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [hterm_sg m s]
    cases pieceAt m s with
    | none => simp
    | some i => rfl
  simp_rw [hsum_S]
  rw [hfold_width]
  unfold D_mult_arith
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  ring

/-- **Exact Cancellation of the `C_clear` Shift at EVERY Finite Place `v`:**
the `C_clear` shift in `framePortal_D_mult_v_eq` equals the sum of the symmetric-block and
scalar-block `C_clear` shifts from `volume_le_sum_localColength`! -/
theorem framePortal_C_shift_cancel {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    {C_clear : ℕ}
    (hclearSym : ∀ k₁ j₁ : Fin (2 * pf.m + 1),
      ∃ z : 𝓞 (EM spec.base pf.M), (z : EM spec.base pf.M) = (C_clear : EM spec.base pf.M) * symMatrix (2 * pf.m) (markMatEM spec pf.M) k₁ j₁)
    (v : FinPlace (EM spec.base pf.M)) {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (hfold_width : ∀ f : Fin fsp.N_part → ℝ,
      ∑ m : Fin K_p, (D_k m).width *
          ∑ s : Fin (S_max + 1), ((v.resPrime.val : ℝ) ^ s.val)⁻¹ * (pieceAt m s).elim 0 f =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).width * f i) :
    (∑ i : Fin fsp.N_part, (fsp.part.piece i).width *
      ∑ g : Gal(EM spec.base pf.M / ℚ), ∑ p_idx : pf.pres.ιP, (fsp.qPktNat i g p_idx : ℝ)) =
    (∑ m : Fin K_p, (D_k m).width *
      ∑ x : (Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
        ((symLeadReq fsp v hclearSym pieceAt m).order x : ℝ) *
          ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclearSym pieceAt m).slot x).1)⁻¹) +
    ∑ h : pf.pres.ιH, ∑ m : Fin K_p, (D_k m).width *
      ∑ x : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ),
        ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).order x : ℝ) *
          ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).slot x).1)⁻¹ := by
  -- Fold the symmetric sum via `hfold_width`.
  have hsym_fold :
      (∑ m : Fin K_p, (D_k m).width *
        ∑ x : (Fin (S_max + 1) × Fin (2 * pf.m + 1)) × Gal(EM spec.base pf.M / ℚ),
          ((symLeadReq fsp v hclearSym pieceAt m).order x : ℝ) *
            ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclearSym pieceAt m).slot x).1)⁻¹) =
      ∑ i : Fin fsp.N_part, (fsp.part.piece i).width *
        ∑ g : Gal(EM spec.base pf.M / ℚ), ∑ k_idx : Fin (2 * pf.m + 1), (fsp.qSymNat i k_idx : ℝ) := by
    rw [← hfold_width]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [Fintype.sum_prod_type_right, Finset.sum_comm]
    have h1 : ∀ s : Fin (S_max + 1),
        (∑ g : Gal(EM spec.base pf.M / ℚ), ∑ k_rev : Fin (2 * pf.m + 1),
          ((symLeadReq fsp v hclearSym pieceAt m).order ((s, k_rev), g) : ℝ) *
            ((v.resPrime.val : ℝ) ^ s.val)⁻¹) =
        ((v.resPrime.val : ℝ) ^ s.val)⁻¹ *
          (pieceAt m s).elim 0 fun i => ∑ g : Gal(EM spec.base pf.M / ℚ),
            ∑ k_idx : Fin (2 * pf.m + 1), (fsp.qSymNat i k_idx : ℝ) := fun s => by
      simp_rw [← Finset.sum_mul, mul_comm _ (((v.resPrime.val : ℝ) ^ s.val)⁻¹)]
      congr 1
      cases hEq : pieceAt m s with
      | none =>
        simp [symLeadReq, hEq]
      | some i =>
        dsimp only [Option.elim_some]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Equiv.sum_comp Fin.revPerm]
        refine Finset.sum_congr rfl fun k_idx _ => ?_
        dsimp only [symLeadReq]
        rw [hEq, Option.elim_some, Fin.revPerm_apply, fsp.hqSym_eq i k_idx, Fin.val_rev]
        have hk := k_idx.isLt
        have hsub : 2 * pf.m - (2 * pf.m + 1 - (k_idx.val + 1)) = k_idx.val := by omega
        rw [hsub]
    have hswap : (∑ x : Gal(EM spec.base pf.M / ℚ), ∑ y : Fin (S_max + 1) × Fin (2 * pf.m + 1),
        ((symLeadReq fsp v hclearSym pieceAt m).order (y, x) : ℝ) *
          ((v.resPrime.val : ℝ) ^ ((symLeadReq fsp v hclearSym pieceAt m).slot (y, x)).1)⁻¹) =
        ∑ s : Fin (S_max + 1), ∑ g : Gal(EM spec.base pf.M / ℚ), ∑ k_rev : Fin (2 * pf.m + 1),
          ((symLeadReq fsp v hclearSym pieceAt m).order ((s, k_rev), g) : ℝ) *
            ((v.resPrime.val : ℝ) ^ s.val)⁻¹ := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rfl
    rw [Finset.sum_comm, hswap]
    exact Finset.sum_congr rfl fun s _ => h1 s
  -- Fold each scalar sum via `hfold_width`.
  have hsc_fold : ∀ h : pf.pres.ιH,
      (∑ m : Fin K_p, (D_k m).width *
        ∑ x : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ),
          ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).order x : ℝ) *
            ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qScNat i g h) m).slot x).1)⁻¹) =
      ∑ i : Fin fsp.N_part, (fsp.part.piece i).width *
        ∑ g : Gal(EM spec.base pf.M / ℚ), (fsp.qScNat i g h : ℝ) := fun h => by
    rw [← hfold_width]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [reqOfProfile]
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    cases hEq : pieceAt m s with
    | none => simp
    | some i => simp
  rw [hsym_fold]
  simp_rw [hsc_fold]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← mul_add]
  congr 1
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun h g => (fsp.qScNat i g h : ℝ)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  -- Apply `pf.pres.hsum_ord` at `(eG g, pieceMid fsp i)`!
  have ho := pf.pres.hsum_ord (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) (pieceMid fsp i)
  have hu := pieceMid_mem fsp i
  simp_rw [fsp.hqPkt_on i g _ (pieceMid fsp i) hu,
    fsp.hqSym_on i g _ (pieceMid fsp i) hu,
    fsp.hqSc_on i g _ (pieceMid fsp i) hu] at ho
  exact ho

/-- Global sum of the portal `C_v_sum` term over all finite places above `S` equals
`∑ p_idx, pf.X.C_pkt p_idx`! -/
theorem framePortal_C_v_sum_global {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (S : Finset Nat.Primes) (hSP_sub : pf.S_P ⊆ S)
    (hS_ratio : ∀ p : Nat.Primes, (p.val : ℝ) ≤ fsp.u_max / fsp.u_min → p ∈ S)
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
    (instLO : ∀ v, LinearOrder (Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ))) :
    ∑ v ∈ S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val),
        v.place.weight *
          (∑ j : Fin (Fintype.card pf.pres.ιP), ∑ m : Fin (K_p v), (D_k v m).width *
            @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (instLO v)
              (framePortalReqI fsp v (pieceAt v) m j).slot
              (fun a => ((framePortalReqI fsp v (pieceAt v) m j).order a : ℝ))) =
      ∑ p_idx : pf.pres.ιP, pf.X.C_pkt p_idx := by
  let V := S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val)
  rw [Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _, Finset.sum_comm,
    ← Equiv.sum_comp (Fintype.equivFin pf.pres.ιP)]
  refine Finset.sum_congr rfl fun p_idx _ => ?_
  rw [pf.hX_C_pkt p_idx]
  have heq : ∀ v ∈ V,
      v.place.weight *
        (∑ m : Fin (K_p v), (D_k v m).width *
          @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (instLO v)
            (framePortalReqI fsp v (pieceAt v) m (Fintype.equivFin pf.pres.ιP p_idx)).slot
            (fun a => ((framePortalReqI fsp v (pieceAt v) m (Fintype.equivFin pf.pres.ιP p_idx)).order a : ℝ))) =
      v.place.weight *
        (∑ m : Fin (K_p v), (D_k v m).width *
          @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (instLO v)
            (reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qPktNat i g p_idx) m).slot
            (fun a => ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.qPktNat i g p_idx) m).order a : ℝ))) :=
    fun v _ => by
      dsimp only [framePortalReqI]
      simp_rw [Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl heq]
  exact sum_placeWeight_pairContactSum_eq_C_slot pf fsp.part fsp.hu_min fsp.hbounds
    (pf.pres.q_pkt p_idx) (fun i g => fsp.qPktNat i g p_idx)
    (fun i g u hu => fsp.hqPkt_on i g p_idx u hu) (fun g u hu => fsp.hqPkt_out g p_idx u hu)
    S hSP_sub hS_ratio D₀ (fun v _ => hD₀ v) (fun v _ => hD₀_le v) K_p S_max D_k pieceAt
    (fun v _ => hD_disj v) (fun v _ => hD_union v) (fun v _ => hgt_Smax v)
    (fun v _ m s => by have h' := hpieceAt v m s; cases hEq : pieceAt v m s <;> (rw [hEq] at h'; exact h'))
    instLO

/-! ### 4.4 Global Product Formula for `D_mult` (`frame_product_formula_D_mult`) -/

/-- Field-level product formula: for ANY `x : K` covered by a finite set of places `V`
(`∀ v ∉ V, v.abv x = 1`), `∑ v ∈ V, v.place.weight * (-Real.log (v.abv x))` equals the mean
archimedean log-norm `(∑ σ : K →+* ℂ, Real.log ‖σ x‖) / |K →+* ℂ|`. -/
lemma sum_log_abv_eq_expect_field {K : Type} [Field K] [NumberField K]
    (x : K) {V : Finset (FinPlace K)} (hcov : ∀ v : FinPlace K, v ∉ V → v.abv x = 1) :
    ∑ v ∈ V, v.place.weight * (-Real.log (v.abv x)) =
      (∑ σ : K →+* ℂ, Real.log ‖σ x‖) / (Fintype.card (K →+* ℂ) : ℝ) := by
  have ht := (Weighted.total_log x).neg
  have heq : Weighted.wsum (fun v : FinPlace K => -Real.log (v.abv x)) =
      𝔼 σ : K →+* ℂ, Real.log ‖σ x‖ := by
    simpa [Finset.expect_neg_distrib] using ht.eq
  have hexp : (𝔼 σ : K →+* ℂ, Real.log ‖σ x‖) =
      (∑ σ : K →+* ℂ, Real.log ‖σ x‖) / (Fintype.card (K →+* ℂ) : ℝ) := by
    rw [Finset.expect_univ, Fintype.card_eq_nat_card, NNRat.smul_def, div_eq_inv_mul]
    push_cast; rfl
  rw [← hexp, ← heq, Weighted.wsum, finsum_eq_sum_of_support_subset]
  intro v hv
  by_contra hn
  exact hv (by simp [hcov v hn])

/-- If a prime-fiber union `S_p.biUnion (fun p => pPlaces K p.val)` covers all finite places where
`v.abv x ≠ 1`, then it also covers all finite places where `v.abv (g x) ≠ 1` for every `g : Gal(K/ℚ)`. -/
lemma abv_gal_eq_one_of_primes {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (S_p : Finset Nat.Primes) (x : K)
    (hcov : ∀ v : FinPlace K, v ∉ S_p.biUnion (fun p : Nat.Primes => pPlaces K p.val) → v.abv x = 1)
    (g : Gal(K / ℚ)) :
    ∀ v : FinPlace K, v ∉ S_p.biUnion (fun p : Nat.Primes => pPlaces K p.val) → v.abv (g x) = 1 := by
  intro v hv
  have hv' : v.comap g.toRingHom ∉ S_p.biUnion (fun p : Nat.Primes => pPlaces K p.val) := by
    intro hmem
    apply hv
    rw [Finset.mem_biUnion] at hmem ⊢
    obtain ⟨p, hp, hvp⟩ := hmem
    refine ⟨p, hp, mem_pPlaces.mpr ?_⟩
    have hres := congrArg Subtype.val (FinPlace.resPrime_comap g.toRingHom v)
    exact hres.symm.trans (mem_pPlaces.mp hvp)
  have h1 := hcov (v.comap g.toRingHom) hv'
  rwa [FinPlace.abv_comap] at h1

/-- **Global Product Formula for `D_mult` (`frame_product_formula_D_mult`):**
for ANY finite set of places `S_all` covering all places where any `v.abv (g (a p_idx)) ≠ 1`
or `v.abv (g (pf.mfr.D_piece (eG g) c₀)) ≠ 1`,
`∑ v ∈ S_all, v.place.weight * D_mult_arith fsp a v = pf.X.D_mult_int - ∑ p_idx, pf.X.R_pkt p_idx * SymTransferInputs.FiniteFrame.meanLogScale a p_idx`! -/
theorem frame_product_formula_D_mult {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (S_all : Finset (FinPlace (EM spec.base pf.M)))
    (hcov_a : ∀ (p_idx : pf.pres.ιP) (g : Gal(EM spec.base pf.M / ℚ)),
      ∀ v : FinPlace (EM spec.base pf.M), v ∉ S_all → v.abv (g (a p_idx : EM spec.base pf.M)) = 1)
    (hcov_D : ∀ (g : Gal(EM spec.base pf.M / ℚ)) (c₀ : Fin pf.q.N),
      ∀ v : FinPlace (EM spec.base pf.M), v ∉ S_all →
        v.abv (g (pf.mfr.D_piece (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram g) c₀)) = 1) :
    ∑ v ∈ S_all, v.place.weight * D_mult_arith fsp a v =
      pf.X.D_mult_int - ∑ p_idx : pf.pres.ιP,
        pf.X.R_pkt p_idx * SymTransferInputs.FiniteFrame.meanLogScale a p_idx := by
  let eG := galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram
  -- Galois invariance of the archimedean average `∑ σ : E →+* ℂ, Real.log ‖σ (g x)‖ = ∑ σ, Real.log ‖σ x‖`.
  have hgal_arch : ∀ (g : Gal(EM spec.base pf.M / ℚ)) (x : EM spec.base pf.M),
      (∑ σ : EM spec.base pf.M →+* ℂ, Real.log ‖σ (g x)‖) = ∑ σ : EM spec.base pf.M →+* ℂ, Real.log ‖σ x‖ := by
    intro g x
    let eEmb : (EM spec.base pf.M →+* ℂ) ≃ (EM spec.base pf.M →+* ℂ) :=
      { toFun := fun σ => σ.comp g.toRingHom
        invFun := fun σ => σ.comp g⁻¹.toRingHom
        left_inv := fun σ => by ext y; simp
        right_inv := fun σ => by ext y; simp }
    exact Equiv.sum_comp eEmb (fun σ : EM spec.base pf.M →+* ℂ => Real.log ‖σ x‖)
  -- Core width sum: `∑_{i : coreOf i = some c₀} width i = MetricFlag.pieceMass pf.q.core c₀`!
  have hcore_width : ∀ c₀ : Fin pf.q.N,
      ∑ i ∈ Finset.univ.filter (fun i : Fin fsp.N_part => fsp.coreOf i = some c₀),
        (fsp.part.piece i).width = MetricFlag.pieceMass pf.q.core c₀ := by
    intro c₀
    let S_c := Finset.univ.filter (fun i : Fin fsp.N_part => fsp.coreOf i = some c₀)
    have hdisj : (S_c : Set (Fin fsp.N_part)).PairwiseDisjoint (fun i => (fsp.part.piece i : Set ℝ)) :=
      fun i₁ _ i₂ _ hne => fsp.part.disjoint_coe hne
    have hunion : (⋃ i ∈ S_c, (fsp.part.piece i : Set ℝ)) =
        Set.Ico (pf.q.core.ℓ c₀) (pf.q.core.r c₀) := by
      ext u
      simp only [Set.mem_iUnion, S_c, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hc, hu⟩
        rw [Band.coe_eq] at hu
        have hb := fsp.hcore_some i c₀ hc
        exact ⟨hb.1.trans hu.1, hu.2.trans_le hb.2⟩
      · intro hu
        obtain ⟨i, hi, hc⟩ := fsp.hcore_cover c₀ u hu
        exact ⟨i, hc, hi⟩
    have hℓ_pos : 0 < pf.q.core.ℓ c₀ := pf.q.core.ℓ_pos c₀
    have hℓ_lt : pf.q.core.ℓ c₀ < pf.q.core.r c₀ := (pf.q.core.hcore c₀).2.1
    have hcont : ContinuousOn (fun z : ℝ => (1 : ℝ) / z ^ 2) (Set.Icc (pf.q.core.ℓ c₀) (pf.q.core.r c₀)) :=
      continuousOn_const.div (continuousOn_pow 2) fun z hz => pow_ne_zero 2 (lt_of_lt_of_le hℓ_pos hz.1).ne'
    have hint := intervalIntegral_eq_sum_bands S_c fsp.part.piece hℓ_lt.le hdisj hunion
      (hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    have hmass_eq : MetricFlag.pieceMass pf.q.core c₀ = ∫ z in pf.q.core.ℓ c₀..pf.q.core.r c₀, (1 : ℝ) / z ^ 2 := by
      unfold MetricFlag.pieceMass
      rw [← R_int_eq hℓ_pos (hℓ_pos.trans hℓ_lt)]
      rfl
    rw [hmass_eq, hint]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (fsp.part.piece i).width = intervalMass (fsp.part.piece i).lo (fsp.part.piece i).hi
    rw [R_int_eq (fsp.part.piece i).pos ((fsp.part.piece i).pos.trans (fsp.part.piece i).lt)]
    rfl
  -- Split `D_mult_arith fsp a v` into the `D_piece` sum and the `a p_idx` sum, and swap with `∑ v ∈ S_all`!
  unfold D_mult_arith
  have hsplit_v : ∀ v : FinPlace (EM spec.base pf.M),
      v.place.weight *
        (∑ i : Fin fsp.N_part, (fsp.part.piece i).width *
          ∑ g : Gal(EM spec.base pf.M / ℚ),
            ((match fsp.coreOf i with
              | some c₀ => -Real.log (v.abv (g (pf.mfr.D_piece (eG g) c₀)))
              | none => 0) +
             ∑ p_idx : pf.pres.ιP, (fsp.qPktNat i g p_idx : ℝ) * Real.log (v.abv (g (a p_idx : EM spec.base pf.M))))) =
      (∑ i : Fin fsp.N_part, (fsp.part.piece i).width *
        ∑ g : Gal(EM spec.base pf.M / ℚ),
          v.place.weight *
            match fsp.coreOf i with
            | some c₀ => -Real.log (v.abv (g (pf.mfr.D_piece (eG g) c₀)))
            | none => 0) -
      (∑ p_idx : pf.pres.ιP, ∑ i : Fin fsp.N_part, (fsp.part.piece i).width *
        ∑ g : Gal(EM spec.base pf.M / ℚ),
          (fsp.qPktNat i g p_idx : ℝ) * (v.place.weight * (-Real.log (v.abv (g (a p_idx : EM spec.base pf.M)))))) := by
    intro v
    have h1 : ∀ i : Fin fsp.N_part,
        v.place.weight * ((fsp.part.piece i).width *
          ∑ g : Gal(EM spec.base pf.M / ℚ),
            ((match fsp.coreOf i with
              | some c₀ => -Real.log (v.abv (g (pf.mfr.D_piece (eG g) c₀)))
              | none => 0) +
             ∑ p_idx : pf.pres.ιP, (fsp.qPktNat i g p_idx : ℝ) * Real.log (v.abv (g (a p_idx : EM spec.base pf.M))))) =
        (fsp.part.piece i).width *
          (∑ g : Gal(EM spec.base pf.M / ℚ),
            v.place.weight *
              match fsp.coreOf i with
              | some c₀ => -Real.log (v.abv (g (pf.mfr.D_piece (eG g) c₀)))
              | none => 0) -
        (fsp.part.piece i).width *
          (∑ p_idx : pf.pres.ιP, ∑ g : Gal(EM spec.base pf.M / ℚ),
            (fsp.qPktNat i g p_idx : ℝ) * (v.place.weight * (-Real.log (v.abv (g (a p_idx : EM spec.base pf.M)))))) := fun i => by
      rw [Finset.sum_add_distrib, mul_add, mul_add, mul_left_comm, Finset.mul_sum]
      rw [sub_eq_add_neg]
      congr 1
      rw [mul_left_comm, ← mul_neg]
      congr 1
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p_idx _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun v _ => hsplit_v v, Finset.sum_sub_distrib]
  congr 1
  · -- Part 1: `D_piece` sum = `pf.X.D_mult_int`!
    rw [Finset.sum_comm]
    have hinner1 : ∀ i : Fin fsp.N_part,
        (∑ v ∈ S_all, (fsp.part.piece i).width *
          ∑ g : Gal(EM spec.base pf.M / ℚ),
            v.place.weight *
              match fsp.coreOf i with
              | some c₀ => -Real.log (v.abv (g (pf.mfr.D_piece (eG g) c₀)))
              | none => 0) =
        (fsp.part.piece i).width *
          match fsp.coreOf i with
          | some c₀ => ∑ g : Gal(EM spec.base pf.M / ℚ),
              (∑ σ : EM spec.base pf.M →+* ℂ, Real.log ‖σ (pf.mfr.D_piece (eG g) c₀)‖) /
                (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ)
          | none => 0 := fun i => by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      cases hco : fsp.coreOf i with
      | none => simp
      | some c₀ =>
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [sum_log_abv_eq_expect_field (g (pf.mfr.D_piece (eG g) c₀)) (hcov_D g c₀),
          hgal_arch g (pf.mfr.D_piece (eG g) c₀)]
    rw [Finset.sum_congr rfl fun i _ => hinner1 i, pf.hX_D_mult, pf.mfr.hD_mult_int_eq]
    -- Group `∑ i : Fin fsp.N_part` by `fsp.coreOf i = some c₀`!
    have hgroup :
        (∑ i : Fin fsp.N_part, (fsp.part.piece i).width *
          match fsp.coreOf i with
          | some c₀ => ∑ g : Gal(EM spec.base pf.M / ℚ),
              (∑ σ : EM spec.base pf.M →+* ℂ, Real.log ‖σ (pf.mfr.D_piece (eG g) c₀)‖) /
                (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ)
          | none => 0) =
        ∑ c₀ : Fin pf.q.N,
          (∑ i ∈ Finset.univ.filter (fun i : Fin fsp.N_part => fsp.coreOf i = some c₀),
            (fsp.part.piece i).width) *
          ∑ g : Gal(EM spec.base pf.M / ℚ),
            (∑ σ : EM spec.base pf.M →+* ℂ, Real.log ‖σ (pf.mfr.D_piece (eG g) c₀)‖) /
              (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ) := by
      have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin fsp.N_part)))
        (g := fsp.coreOf) (f := fun i => (fsp.part.piece i).width *
          match fsp.coreOf i with
          | some c₀ => ∑ g : Gal(EM spec.base pf.M / ℚ),
              (∑ σ : EM spec.base pf.M →+* ℂ, Real.log ‖σ (pf.mfr.D_piece (eG g) c₀)‖) /
                (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ)
          | none => 0)
      rw [← hfib, Fintype.sum_option]
      have hnone0 : ∑ i ∈ Finset.univ.filter (fun i : Fin fsp.N_part => fsp.coreOf i = none),
          (fsp.part.piece i).width *
            (match fsp.coreOf i with
            | some c₀ => ∑ g : Gal(EM spec.base pf.M / ℚ),
                (∑ σ : EM spec.base pf.M →+* ℂ, Real.log ‖σ (pf.mfr.D_piece (eG g) c₀)‖) /
                  (Fintype.card (EM spec.base pf.M →+* ℂ) : ℝ)
            | none => 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2, mul_zero]
      rw [hnone0, zero_add]
      refine Finset.sum_congr rfl fun c₀ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hgroup]
    simp_rw [hcore_width, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp eG.toEquiv]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c₀ _ => mul_comm _ _
  · -- Part 2: `a p_idx` sum = `∑ p_idx, pf.X.R_pkt p_idx * pf.frame.meanLogScale a p_idx`!
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p_idx _ => ?_
    rw [pf.hX_R_pkt p_idx, R_slot_eq_sum_width fsp.part eG (pf.pres.q_pkt p_idx)
      (fun i g => (fsp.qPktNat i g p_idx : ℝ)) fsp.hdisj
      (fun i g u hu => fsp.hqPkt_on i g p_idx u hu) (fun g u hu => fsp.hqPkt_out g p_idx u hu)]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.mul_sum, sum_log_abv_eq_expect_field (g (a p_idx : EM spec.base pf.M)) (hcov_a p_idx g),
      hgal_arch g (a p_idx : EM spec.base pf.M)]
    rfl

/-! ### 4.5 Ordered Log-Volume Identities under `frameFlatEquiv` (`frame_ordered_logVolume_identities`) -/

/-- Column-reindexing invariance of `frameLogGram`: for any `PosDef` metric `G` and any
coordinate equivalence `e : ι₁ ≃ ι₂`, `frameLogGram (G.reindex e e) (P.submatrix id e.symm) = frameLogGram G P`. -/
lemma frameLogGram_reindex_posDef {I ι₁ ι₂ : Type*} [Fintype I] [Fintype ι₁] [Fintype ι₂]
    {G : Matrix ι₁ ι₁ ℂ} (hG : G.PosDef) (e : ι₁ ≃ ι₂) (P : Matrix I ι₁ ℂ) :
    frameLogGram (G.reindex e e) (P.submatrix id e.symm) = frameLogGram G P := by
  have hinv_re : (G.reindex e e)⁻¹ = G⁻¹.reindex e e := by
    have hmul : (G.reindex e e) * (G⁻¹.reindex e e) = 1 := by
      rw [matrix_reindex_mul, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
        matrix_reindex_one]
    exact Matrix.inv_eq_right_inv hmul
  have hgram : (P.submatrix id e.symm) * (G.reindex e e)⁻¹ * (P.submatrix id e.symm)ᴴ =
      P * G⁻¹ * Pᴴ := by
    rw [hinv_re]
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
      Matrix.conjTranspose_apply, id_eq]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    congr 1
    · rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k₁ _ => by simp
    · simp
  unfold frameLogGram
  rw [hgram]

/-- Row-reindexing invariance of `frameLogGram`: for any metric `G` and any row equivalence
`e : I₁ ≃ I₂`, `frameLogGram G (P.submatrix e id) = frameLogGram G P`. -/
lemma frameLogGram_row_reindex {I₁ I₂ ι : Type*} [Fintype I₁] [Fintype I₂] [Fintype ι]
    (G : Matrix ι ι ℂ) (e : I₁ ≃ I₂) (P : Matrix I₂ ι ℂ) :
    frameLogGram G (P.submatrix e id) = frameLogGram G P := by
  unfold frameLogGram
  have hgram : (P.submatrix e id) * G⁻¹ * (P.submatrix e id)ᴴ =
      (P * G⁻¹ * Pᴴ).reindex e.symm e.symm := by
    apply Matrix.ext; intro i₁ i₂
    simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.conjTranspose_apply]
  rw [hgram, Matrix.det_reindex_self]

/-- Hermitian complex matrices with identical real quadratic forms `(star y ⬝ᵥ M *ᵥ y).re` are equal. -/
private lemma matrix_eq_of_isHermitian_re_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hquad : ∀ y : ι → ℂ, (star y ⬝ᵥ A *ᵥ y).re = (star y ⬝ᵥ B *ᵥ y).re) :
    A = B := by
  let D : Matrix ι ι ℂ := A - B
  have hDH : D.IsHermitian := hA.sub hB
  have hDre : ∀ y : ι → ℂ, (star y ⬝ᵥ D *ᵥ y).re = 0 := fun y => by
    dsimp only [D]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hquad y, sub_self]
  have hD0 : ∀ y : ι → ℂ, star y ⬝ᵥ D *ᵥ y = 0 := fun y => by
    have hconj : star (star y ⬝ᵥ D *ᵥ y) = star y ⬝ᵥ D *ᵥ y := by
      have h1 := congrArg (fun M : Matrix ι ι ℂ => star y ⬝ᵥ M *ᵥ y) hDH.eq
      calc star (star y ⬝ᵥ D *ᵥ y) = star (D *ᵥ y) ⬝ᵥ y := by
              simp [dotProduct, mul_comm]
        _ = (star y ᵥ* Dᴴ) ⬝ᵥ y := by
              congr 1; ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
        _ = star y ⬝ᵥ Dᴴ *ᵥ y := by rw [Matrix.dotProduct_mulVec]
        _ = star y ⬝ᵥ D *ᵥ y := h1
    have him : (star y ⬝ᵥ D *ᵥ y).im = 0 := Complex.conj_eq_iff_im.mp hconj
    exact Complex.ext (hDre y) him
  have hsingle : ∀ (a b : ι) (ca cb : ℂ),
      star (Pi.single a ca) ⬝ᵥ D *ᵥ Pi.single b cb = star ca * cb * D a b := fun a b ca cb => by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl, Finset.sum_eq_single b]
      · rw [ite_eq_left rfl]; ring
      · intro y _ hne; rw [ite_eq_right hne, mul_zero]
      · intro hc; exact absurd (Finset.mem_univ b) hc
    · intro x _ hne; rw [ite_eq_right hne, star_zero, zero_mul]
    · intro hc; exact absurd (Finset.mem_univ a) hc
  have hpair : ∀ (a b : ι) (ca cb : ℂ),
      star (Pi.single a ca + Pi.single b cb) ⬝ᵥ D *ᵥ (Pi.single a ca + Pi.single b cb) =
        star ca * ca * D a a + star ca * cb * D a b + star cb * ca * D b a + star cb * cb * D b b :=
    fun a b ca cb => by
      rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hsingle a a ca ca, hsingle a b ca cb, hsingle b a cb ca, hsingle b b cb cb]
      ring
  have hdiag : ∀ i : ι, D i i = 0 := fun i => by
    have h := hD0 (Pi.single i (1 : ℂ))
    rw [hsingle i i 1 1, star_one, one_mul, one_mul] at h
    exact h
  apply Matrix.ext; intro i j
  by_cases hij : i = j
  · subst hij; exact sub_eq_zero.mp (hdiag i)
  · have hsum1 : D i j + D j i = 0 := by
      have h := hD0 (Pi.single i (1 : ℂ) + Pi.single j (1 : ℂ))
      rw [hpair i j 1 1, hdiag i, hdiag j, star_one] at h
      linear_combination h
    have hsum2 : Complex.I * D i j - Complex.I * D j i = 0 := by
      have h := hD0 (Pi.single i (1 : ℂ) + Pi.single j Complex.I)
      rw [hpair i j 1 Complex.I, hdiag i, hdiag j, star_one, Complex.star_def, Complex.conj_I] at h
      linear_combination h
    have hDij : D i j = 0 := by
      have h2 : D i j - D j i = 0 := by
        have h' : Complex.I * (D i j - D j i) = 0 := by linear_combination hsum2
        exact (mul_eq_zero.mp h').resolve_left Complex.I_ne_zero
      have h3 : (2 : ℂ) * D i j = 0 := by linear_combination hsum1 + h2
      exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
    exact sub_eq_zero.mp hDij

/-- Reindexing preserves `Matrix.PosDef` over `ℂ`. -/
private lemma posDef_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G : Matrix ι₁ ι₁ ℂ} (hG : G.PosDef) (e : ι₁ ≃ ι₂) :
    (G.reindex e e).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hG ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · apply Matrix.ext; intro i j
    simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrArg (fun M : Matrix ι₁ ι₁ ℂ => M (e.symm i) (e.symm j)) hG.1.eq
  · have hx' : x ∘ e ≠ 0 := fun h0 => hx (funext fun j => by
      have h := congrFun h0 (e.symm j)
      simpa [Function.comp_apply] using h)
    have hdot : star x ⬝ᵥ (G.reindex e e) *ᵥ x = star (x ∘ e) ⬝ᵥ G *ᵥ (x ∘ e) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
        Pi.star_apply, Function.comp_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Equiv.symm_apply_apply]
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hdot]
    exact hG.2 hx'

/-- `Fin.rev`-reindexed graph metric `G_rev a A σ` on `Fin (frameTotalRank pf)` matching `L_pkt_flat`
and `frameBlocks`. -/
def frameGraphMetricFlat (pf : PresentedFrame spec)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (σ : EM spec.base pf.M →+* ℂ) :
    Matrix (Fin (frameTotalRank pf)) (Fin (frameTotalRank pf)) ℂ :=
  (pf.frame.graphMetric a A σ).reindex (frameFlatEquiv pf).symm (frameFlatEquiv pf).symm

lemma frameGraphMetricFlat_posDef (pf : PresentedFrame spec)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (σ : EM spec.base pf.M →+* ℂ) :
    (frameGraphMetricFlat pf a A σ).PosDef :=
  posDef_reindex (frameGraphMatrix_posDef σ _ _ a A) (frameFlatEquiv pf).symm

lemma frameGraphMetricFlat_eq_frameGraphMatrix (pf : PresentedFrame spec)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M)))
    (σ : EM spec.base pf.M →+* ℂ) :
    frameGraphMetricFlat pf a A σ =
      frameGraphMatrix σ
        (fun j : Fin (Fintype.card pf.pres.ιP) =>
          pf.X.B_pkt ((Fintype.equivFin pf.pres.ιP).symm j) / (Fintype.card pf.F_data.G : ℝ))
        (fun j col => pf.frame.rows ((Fintype.equivFin pf.pres.ιP).symm j) (frameFlatEquiv pf col))
        (fun j => a ((Fintype.equivFin pf.pres.ιP).symm j))
        (A.reindex (frameFlatEquiv pf).symm (frameFlatEquiv pf).symm) := by
  refine matrix_eq_of_isHermitian_re_quad (frameGraphMetricFlat_posDef pf a A σ).isHermitian
    (frameGraphMatrix_posDef σ _ _ _ _).isHermitian fun y => ?_
  rw [frameGraphMatrix_apply]
  have hre : (star y ⬝ᵥ frameGraphMetricFlat pf a A σ *ᵥ y).re =
      (star (y ∘ (frameFlatEquiv pf).symm) ⬝ᵥ
        pf.frame.graphMetric a A σ *ᵥ (y ∘ (frameFlatEquiv pf).symm)).re := by
    congr 1
    simp only [frameGraphMetricFlat, dotProduct, Matrix.mulVec, Matrix.reindex_apply,
      Matrix.submatrix_apply, Function.comp_apply, Pi.star_apply]
    rw [← Equiv.sum_comp (frameFlatEquiv pf)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [← Equiv.sum_comp (frameFlatEquiv pf)]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [hre, SymTransferInputs.FiniteFrame.graphMetric, frameGraphMatrix_apply]
  unfold frameGraphSq frameRow
  congr 1
  · congr 1
    · congr 1
      rw [← Equiv.sum_comp (frameFlatEquiv pf)]
      refine Finset.sum_congr rfl fun j _ => by simp
    · rw [← Equiv.sum_comp (frameFlatEquiv pf)]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; congr 1
      rw [← Equiv.sum_comp (frameFlatEquiv pf)]
      refine Finset.sum_congr rfl fun j _ => by simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  · rw [← Equiv.sum_comp (Fintype.equivFin pf.pres.ιP).symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; congr 1; dsimp only; congr 1; congr 1
    rw [← Equiv.sum_comp (frameFlatEquiv pf)]
    refine Finset.sum_congr rfl fun l _ => by simp

/-- Flat-coordinate block quotient `frameFlatBlockQuotient pf blk` on `Fin (frameTotalRank pf)`
obtained by reindexing `orderedBlockQuotient` along `frameFlatEquiv pf`. -/
def frameFlatBlockQuotient (pf : PresentedFrame spec) (blk : Fin (frameNumBlocks pf)) :
    FrameQuotient (EM spec.base pf.M →+* ℂ) (Fin (frameTotalRank pf)) where
  baseRank := (pf.frame.block (pf.mfr.blockEquiv blk)).baseRank
  rank := (pf.frame.block (pf.mfr.blockEquiv blk)).rank
  rows σ := ((pf.frame.block (pf.mfr.blockEquiv blk)).rows σ).submatrix id (frameFlatEquiv pf)
  independent σ := by
    have hli := (pf.frame.block (pf.mfr.blockEquiv blk)).independent σ
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    refine hli c (funext fun col => ?_)
    have h1 := congrFun hc ((frameFlatEquiv pf).symm col)
    simpa [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.submatrix_apply] using h1

/-- Flat-coordinate symmetric flag quotient `frameFlatFlagQuotient fsp v k_rev` on
`Fin (frameTotalRank pf)` whose rows are the preceding-block standard basis rows followed by the
first `k_rev.val + 1` rows of `(symFlagMatrixIntFrame pf v).map σ` on the symmetric
coordinates `Fin.castAdd _`. -/
def frameFlatFlagQuotient {pf : PresentedFrame spec} (_fsp : FrameSlotPartition pf)
    (v : FinPlace (EM spec.base pf.M)) (k_rev : Fin (2 * pf.m + 1)) :
    FrameQuotient (EM spec.base pf.M →+* ℂ) (Fin (frameTotalRank pf)) where
  baseRank := (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none)).card + k_rev.val
  rank := 1
  rows σ := Matrix.of fun i col =>
    Fin.addCases (motive := fun _ => ℂ)
      (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none) i₁ (frameFlatEquiv pf col))
      (fun i₂ => Fin.addCases (motive := fun _ => ℂ)
        (fun l_rev => σ (symFlagMatrixIntFrame pf v ⟨i₂.val, by have := i₂.isLt; have := k_rev.isLt; omega⟩ l_rev : EM spec.base pf.M))
        (fun _ => 0) col)
      (Fin.cast (add_assoc _ _ _) i)
  independent σ := by
    -- Match with `orderedSymFlagQuotient` (using `flagMatZ pf v`) reindexed along `frameFlatEquiv pf`!
    let P_v : Matrix (Fin 2) (Fin 2) (EM spec.base pf.M) := (flagMatZ pf v).map (Int.castRingHom (EM spec.base pf.M))
    have hP_det : P_v.det = 1 := by
      change ((Int.castRingHom (EM spec.base pf.M)).mapMatrix (flagMatZ pf v)).det = 1
      rw [← RingHom.map_det, flagMatZ_det, map_one]
    let Q := orderedSymFlagQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv P_v hP_det k_rev.rev
    have hbase : Q.baseRank =
        (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none)).card + k_rev.val := by
      dsimp only [Q, orderedSymFlagQuotient, prependBlockRows, MetricFlag.symFlagQuotient]
      rw [Fin.val_rev]; have := k_rev.isLt; omega
    have hrows_eq : ∀ i col,
        (Matrix.of fun i col =>
          Fin.addCases (motive := fun _ => ℂ)
            (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none) i₁ (frameFlatEquiv pf col))
            (fun i₂ => Fin.addCases (motive := fun _ => ℂ)
              (fun l_rev => σ (symFlagMatrixIntFrame pf v ⟨i₂.val, by have := i₂.isLt; have := k_rev.isLt; omega⟩ l_rev : EM spec.base pf.M))
              (fun _ => 0) col)
            (Fin.cast (add_assoc _ _ _) i)) i col =
        Q.rows σ (Fin.cast (congrArg (· + 1) hbase.symm) i) (frameFlatEquiv pf col) := by
      intro i col
      simp only [Matrix.of_apply, Q, orderedSymFlagQuotient, prependBlockRows, MetricFlag.symFlagQuotient]
      let d₁ := (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none)).card
      have hk_eq : k_rev.val + 1 = (2 * pf.m - k_rev.rev.val) + 1 := by
        rw [Fin.val_rev]; have := k_rev.isLt; omega
      have hcast_eq : Fin.cast (add_assoc d₁ (2 * pf.m - k_rev.rev.val) 1)
          (Fin.cast (congrArg (· + 1) hbase.symm) i) =
          Fin.cast (congrArg (d₁ + ·) hk_eq)
            (Fin.cast (add_assoc d₁ k_rev.val 1) i) := Fin.ext rfl
      rw [hcast_eq]
      generalize Fin.cast (add_assoc d₁ k_rev.val 1) i = j
      refine Fin.addCases (motive := fun j =>
        Fin.addCases (motive := fun _ => ℂ)
          (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none) i₁ (frameFlatEquiv pf col))
          (fun i₂ => Fin.addCases (motive := fun _ => ℂ)
            (fun l_rev => σ (symFlagMatrixIntFrame pf v ⟨i₂.val, by have := i₂.isLt; have := k_rev.isLt; omega⟩ l_rev : EM spec.base pf.M))
            (fun _ => 0) col) j =
        Fin.addCases (motive := fun _ => ℂ)
          (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none) i₁ (frameFlatEquiv pf col))
          (fun i₂ => MetricFlag.padLeftRows (2 * pf.m) pf.pres.ιH (MetricFlag.symPowPrefix (2 * pf.m) ((2 * pf.m - k_rev.rev.val) + 1) _ (P_v.map σ)) i₂ (frameFlatEquiv pf col))
          (Fin.cast (congrArg (d₁ + ·) hk_eq) j))
        (fun i₁ => by
          have hc : Fin.cast (congrArg (d₁ + ·) hk_eq) (Fin.castAdd (k_rev.val + 1) i₁) =
              Fin.castAdd ((2 * pf.m - k_rev.rev.val) + 1) i₁ := Fin.ext rfl
          rw [hc, Fin.addCases_left, Fin.addCases_left])
        (fun i₂ => by
          have hc : Fin.cast (congrArg (d₁ + ·) hk_eq) (Fin.natAdd d₁ i₂) =
              Fin.natAdd d₁ (Fin.cast hk_eq i₂) := Fin.ext rfl
          rw [hc, Fin.addCases_right, Fin.addCases_right]
          refine Fin.addCases (motive := fun col =>
            Fin.addCases (motive := fun _ => ℂ)
              (fun l_rev => σ (symFlagMatrixIntFrame pf v ⟨i₂.val, by have := i₂.isLt; have := k_rev.isLt; omega⟩ l_rev : EM spec.base pf.M))
              (fun _ => 0) col =
            MetricFlag.padLeftRows (2 * pf.m) pf.pres.ιH
              (MetricFlag.symPowPrefix (2 * pf.m) ((2 * pf.m - k_rev.rev.val) + 1) _ (P_v.map σ))
              (Fin.cast hk_eq i₂) (frameFlatEquiv pf col))
            (fun l_rev => by
              rw [Fin.addCases_left, frameFlatEquiv_castAdd]
              dsimp only [MetricFlag.padLeftRows, MetricFlag.symPowPrefix, Matrix.of_apply]
              have hfl := congrArg (fun M => M ⟨i₂.val, by have := i₂.isLt; have := k_rev.isLt; omega⟩ l_rev)
                (symFlagMatrixIntFrame_coe pf v)
              rw [Matrix.map_apply] at hfl
              change σ ((algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))
                (symFlagMatrixIntFrame pf v ⟨i₂.val, _⟩ l_rev)) = _
              rw [hfl, symMatrix_map_ringHom (2 * pf.m) σ P_v, symMatrix_eq_symPowMat_rev]
              congr 1; apply Fin.ext; simp [Fin.val_rev])
            (fun l_sc => by
              rw [Fin.addCases_right, frameFlatEquiv_natAdd]; rfl) col) j
    have hli := Q.independent σ
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    let eI : Fin ((precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none)).card + k_rev.val + 1) ≃
        Fin (Q.baseRank + Q.rank) := finCongr (congrArg (· + 1) hbase.symm)
    have hc' : ∑ j : Fin (Q.baseRank + Q.rank), c (eI.symm j) • (Q.rows σ).row j = 0 := by
      ext col
      have h1 := congrFun hc ((frameFlatEquiv pf).symm col)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply] at h1 ⊢
      rw [← Equiv.sum_comp eI, ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Equiv.symm_apply_apply, hrows_eq i ((frameFlatEquiv pf).symm col), Equiv.apply_symm_apply]
      rfl
    intro i
    have h0 := hli (fun j => c (eI.symm j)) hc' (eI i)
    rwa [Equiv.symm_apply_apply] at h0

/-- **Ordered Block and Flag Log-Volume Identities (`frame_ordered_logVolume_identities`):**
relates `pf.frame.blockVolume a A (pf.mfr.blockEquiv blk)` and `pf.frame.flagCharge a A`
EXACTLY to the `Fin.rev`-reindexed flat metric `frameGraphMetricFlat pf a A` and the flat
quotients `frameFlatBlockQuotient` and `frameFlatFlagQuotient` (matching `L_pkt_flat` and `frameBlocks`)! -/
theorem frame_ordered_logVolume_identities {pf : PresentedFrame spec} (fsp : FrameSlotPartition pf)
    (a : pf.pres.ιP → 𝓞 (EM spec.base pf.M))
    (A : Matrix (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (Fin (2 * pf.m + 1) ⊕ pf.pres.ιH) (𝓞 (EM spec.base pf.M))) :
    (∀ blk : Fin (frameNumBlocks pf),
      pf.frame.blockVolume a A (pf.mfr.blockEquiv blk) =
        (frameFlatBlockQuotient pf blk).logVolume (frameGraphMetricFlat pf a A)) ∧
    pf.frame.flagCharge a A =
      ∑ v ∈ pf.V_set, v.place.weight *
        ∑ k_rev : Fin (2 * pf.m + 1),
          (frameSymBlock fsp).flagWeights v k_rev *
            (frameFlatFlagQuotient fsp v k_rev).logVolume (frameGraphMetricFlat pf a A) := by
  constructor
  · -- Block volumes: direct application of `frameLogGram_reindex_posDef`!
    intro blk
    unfold SymTransferInputs.FiniteFrame.blockVolume FrameQuotient.logVolume
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hpos : (pf.frame.graphMetric a A σ).PosDef := frameGraphMatrix_posDef σ _ _ a A
    have h1 := frameLogGram_reindex_posDef hpos (frameFlatEquiv pf).symm
      ((pf.frame.block (pf.mfr.blockEquiv blk)).rows σ)
    have h2 := frameLogGram_reindex_posDef hpos (frameFlatEquiv pf).symm
      ((pf.frame.block (pf.mfr.blockEquiv blk)).initial σ)
    have h1' : ((pf.frame.block (pf.mfr.blockEquiv blk)).rows σ).submatrix id (frameFlatEquiv pf).symm.symm =
        (frameFlatBlockQuotient pf blk).rows σ := rfl
    have h2' : ((pf.frame.block (pf.mfr.blockEquiv blk)).initial σ).submatrix id (frameFlatEquiv pf).symm.symm =
        (frameFlatBlockQuotient pf blk).initial σ := rfl
    rw [h1'] at h1; rw [h2'] at h2
    rw [← h1, ← h2]
    rfl
  · -- Flag charge: match `(⟨v, hv⟩, k_rev.rev)` with `(v, k_rev)`!
    unfold SymTransferInputs.FiniteFrame.flagCharge
    rw [Fintype.sum_prod_type, Finset.sum_coe_sort_eq_attach pf.V_set]
    rw [← Finset.sum_attach pf.V_set]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k_rev _ => ?_
    -- Step 1: Match weight `pf.frame.weight (v, k_rev.rev) = v.1.place.weight * (frameSymBlock fsp).flagWeights v.1 k_rev`.
    have hw_eq : pf.frame.weight (v, Fin.revPerm k_rev) =
        v.1.place.weight * (frameSymBlock fsp).flagWeights v.1 k_rev := by
      rw [pf.hframe_weight, pf.hX_n_v v, pf.hX_w_v v]
      dsimp only [frameSymBlock, AdmissibleBlock.flagWeights, frameSymData]
      rw [ite_eq_left v.2, ite_eq_left v.2, Fin.revPerm_apply, Fin.val_rev]
      have hk : k_rev.val ≤ 2 * pf.m := by have := k_rev.isLt; omega
      have hsub : ((2 * pf.m + 1 - (k_rev.val + 1) : ℕ) : ℝ) = (2 * pf.m : ℝ) - (k_rev.val : ℝ) := by
        have h1 : 2 * pf.m + 1 - (k_rev.val + 1) = 2 * pf.m - k_rev.val := by omega
        rw [h1, Nat.cast_sub hk]; push_cast; rfl
      rw [hsub]; push_cast; ring
    rw [hw_eq, mul_assoc]
    congr 1
    congr 1
    -- Step 2: Match `(pf.frame.flag (v, k_rev.rev)).logVolume (graphMetric) = (frameFlatFlagQuotient fsp v.1 k_rev).logVolume (G_rev)`!
    rw [pf.hframe_flag]
    unfold FrameQuotient.logVolume
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hpos : (pf.frame.graphMetric a A σ).PosDef := frameGraphMatrix_posDef σ _ _ a A
    let Q := orderedSymFlagQuotient (EM spec.base pf.M) (2 * pf.m) pf.mfr.blockEquiv
      (flagMatEM spec pf.M v.1) (flagMatEM_det spec pf.M v.1) k_rev.rev
    let Qf := frameFlatFlagQuotient fsp v.1 k_rev
    have hbase : Q.baseRank = Qf.baseRank := by
      dsimp only [Q, Qf, orderedSymFlagQuotient, prependBlockRows, MetricFlag.symFlagQuotient, frameFlatFlagQuotient]
      rw [Fin.val_rev]; have := k_rev.isLt; omega
    have hrow_rank : Q.baseRank + Q.rank = Qf.baseRank + Qf.rank := by
      change Q.baseRank + 1 = Qf.baseRank + 1; rw [hbase]
    have hrows_match : Qf.rows σ =
        ((Q.rows σ).submatrix id (frameFlatEquiv pf)).submatrix (Fin.cast hrow_rank.symm) id := by
      apply Matrix.ext; intro i col
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, id_eq]
      let d₁ := (precCols (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none)).card
      change Fin.addCases (motive := fun _ => ℂ)
          (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none) i₁ (frameFlatEquiv pf col))
          (fun i₂ => Fin.addCases (motive := fun _ => ℂ)
            (fun l_rev => σ (symFlagMatrixIntFrame pf v.1 ⟨i₂.val, by have := i₂.isLt; have := k_rev.isLt; omega⟩ l_rev : EM spec.base pf.M))
            (fun _ => 0) col)
          (Fin.cast (add_assoc d₁ k_rev.val 1) i) =
        Fin.addCases (motive := fun _ => ℂ)
          (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none) i₁ (frameFlatEquiv pf col))
          (fun i₂ => MetricFlag.padLeftRows (2 * pf.m) pf.pres.ιH
            (MetricFlag.symPowPrefix (2 * pf.m) ((2 * pf.m - k_rev.rev.val) + 1) _ ((flagMatEM spec pf.M v.1).map σ)) i₂ (frameFlatEquiv pf col))
          (Fin.cast (add_assoc d₁ (2 * pf.m - k_rev.rev.val) 1) (Fin.cast hrow_rank.symm i))
      have hk_eq : k_rev.val + 1 = (2 * pf.m - k_rev.rev.val) + 1 := by
        rw [Fin.val_rev]; have := k_rev.isLt; omega
      have hcast_eq : Fin.cast (add_assoc d₁ (2 * pf.m - k_rev.rev.val) 1)
          (Fin.cast hrow_rank.symm i) =
          Fin.cast (congrArg (d₁ + ·) hk_eq)
            (Fin.cast (add_assoc d₁ k_rev.val 1) i) := Fin.ext rfl
      rw [hcast_eq]
      generalize Fin.cast (add_assoc d₁ k_rev.val 1) i = j
      refine Fin.addCases (motive := fun j =>
        Fin.addCases (motive := fun _ => ℂ)
          (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none) i₁ (frameFlatEquiv pf col))
          (fun i₂ => Fin.addCases (motive := fun _ => ℂ)
            (fun l_rev => σ (symFlagMatrixIntFrame pf v.1 ⟨i₂.val, by have := i₂.isLt; have := k_rev.isLt; omega⟩ l_rev : EM spec.base pf.M))
            (fun _ => 0) col) j =
        Fin.addCases (motive := fun _ => ℂ)
          (fun i₁ => precRowMat (n := 2 * pf.m) pf.mfr.blockEquiv (pf.mfr.blockEquiv.symm none) i₁ (frameFlatEquiv pf col))
          (fun i₂ => MetricFlag.padLeftRows (2 * pf.m) pf.pres.ιH
            (MetricFlag.symPowPrefix (2 * pf.m) ((2 * pf.m - k_rev.rev.val) + 1) _ ((flagMatEM spec pf.M v.1).map σ)) i₂ (frameFlatEquiv pf col))
          (Fin.cast (congrArg (d₁ + ·) hk_eq) j))
        (fun i₁ => by
          have hc : Fin.cast (congrArg (d₁ + ·) hk_eq) (Fin.castAdd (k_rev.val + 1) i₁) =
              Fin.castAdd ((2 * pf.m - k_rev.rev.val) + 1) i₁ := Fin.ext rfl
          rw [hc, Fin.addCases_left, Fin.addCases_left])
        (fun i₂ => by
          have hc : Fin.cast (congrArg (d₁ + ·) hk_eq) (Fin.natAdd d₁ i₂) =
              Fin.natAdd d₁ (Fin.cast hk_eq i₂) := Fin.ext rfl
          rw [hc, Fin.addCases_right, Fin.addCases_right]
          refine Fin.addCases (motive := fun col =>
            Fin.addCases (motive := fun _ => ℂ)
              (fun l_rev => σ (symFlagMatrixIntFrame pf v.1 ⟨i₂.val, by have := i₂.isLt; have := k_rev.isLt; omega⟩ l_rev : EM spec.base pf.M))
              (fun _ => 0) col =
            MetricFlag.padLeftRows (2 * pf.m) pf.pres.ιH
              (MetricFlag.symPowPrefix (2 * pf.m) ((2 * pf.m - k_rev.rev.val) + 1) _ ((flagMatEM spec pf.M v.1).map σ))
              (Fin.cast hk_eq i₂) (frameFlatEquiv pf col))
            (fun l_rev => by
              rw [Fin.addCases_left, frameFlatEquiv_castAdd]
              dsimp only [MetricFlag.padLeftRows, MetricFlag.symPowPrefix, Matrix.of_apply]
              have hfl := congrArg (fun M => M ⟨i₂.val, by have := i₂.isLt; have := k_rev.isLt; omega⟩ l_rev)
                (symFlagMatrixIntFrame_coe pf v.1)
              rw [Matrix.map_apply, flagMatZ_map_eq_flagMatEM pf v.2] at hfl
              change σ ((algebraMap (𝓞 (EM spec.base pf.M)) (EM spec.base pf.M))
                (symFlagMatrixIntFrame pf v.1 ⟨i₂.val, _⟩ l_rev)) = _
              rw [hfl, symMatrix_map_ringHom (2 * pf.m) σ (flagMatEM spec pf.M v.1), symMatrix_eq_symPowMat_rev]
              congr 1; apply Fin.ext; simp [Fin.val_rev])
            (fun l_sc => by
              rw [Fin.addCases_right, frameFlatEquiv_natAdd]; rfl) col) j
    have hinit_match : Qf.initial σ =
        ((Q.initial σ).submatrix id (frameFlatEquiv pf)).submatrix (Fin.cast hbase.symm) id := by
      apply Matrix.ext; intro i col
      dsimp only [FrameQuotient.initial, Matrix.submatrix_apply, id_eq]
      have h1 := congrArg (fun M => M (Fin.castAdd Qf.rank i) col) hrows_match
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, id_eq] at h1
      have hcast : Fin.cast hrow_rank.symm (Fin.castAdd Qf.rank i) =
          Fin.castAdd Q.rank (Fin.cast hbase.symm i) := Fin.ext rfl
      rw [hcast] at h1
      exact h1
    have hrow_fg : frameLogGram (frameGraphMetricFlat pf a A σ) (Qf.rows σ) =
        frameLogGram (pf.frame.graphMetric a A σ) (Q.rows σ) := by
      rw [hrows_match]
      have heC : (Fin.cast hrow_rank.symm : Fin (Qf.baseRank + Qf.rank) → Fin (Q.baseRank + Q.rank)) =
          ⇑(finCongr hrow_rank.symm) := funext fun _ => rfl
      rw [heC, frameLogGram_row_reindex]
      exact frameLogGram_reindex_posDef hpos (frameFlatEquiv pf).symm (Q.rows σ)
    have hinit_fg : frameLogGram (frameGraphMetricFlat pf a A σ) (Qf.initial σ) =
        frameLogGram (pf.frame.graphMetric a A σ) (Q.initial σ) := by
      rw [hinit_match]
      have heC : (Fin.cast hbase.symm : Fin Qf.baseRank → Fin Q.baseRank) =
          ⇑(finCongr hbase.symm) := funext fun _ => rfl
      rw [heC, frameLogGram_row_reindex]
      exact frameLogGram_reindex_posDef hpos (frameFlatEquiv pf).symm (Q.initial σ)
    change frameLogGram (pf.frame.graphMetric a A σ) (Q.rows σ) -
        frameLogGram (pf.frame.graphMetric a A σ) (Q.initial σ) =
      frameLogGram (frameGraphMetricFlat pf a A σ) (Qf.rows σ) -
        frameLogGram (frameGraphMetricFlat pf a A σ) (Qf.initial σ)
    rw [hrow_fg, hinit_fg]

end Section4

end TwoBand.Volume
