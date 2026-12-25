import TwoBand.Volume.CalibratedGraphPrep

/-!
# M3.10 · Prior Leaf-Contact Dilation, Two-Step Subtuple Exchange `Afford`, Decoupling & `eq:D5old` Echoes

Standalone preparation module (zero dependency on `TwoBand.Calibration.TheoremC`) completing all
remaining probe-calculus, contact-dilation, decoupling, and Chebotarev old-echo bridges for
`TwoBand.Volume.CalibratedGraphs`:

1. **Section 1 · Dilated Period-Band Contact, Mass & Log-Length Identities (`eq:D5prior`)**:
   - `period_scale`, `scale_pairwise_disjoint`, `scale_iUnion_eq`: band dilation preserves `Period`,
     pairwise disjointness, and exact union cover.
   - `sum_placeWeight_leafContact_dilated_eq`: sums the dilated leaf contact `((D_k v m).scale c_l).width * pairContactSum`
     weighted by `v.place.weight` over `V_all` to recover `C_slot pf.F_data (pf.pres.d_leaf j l) / c_l`!
   - `sum_len_leafReq_dilated_eq`: evaluates `B_q` on the dilated bands to `B_slot pf.F_data (pf.pres.d_leaf j l)`.
   - `sum_width_pktReq_eq_R_pkt` & `sum_placeWeight_prefix_R_pkt_eq`: evaluates `R_q = pf.X.R_pkt j`
     and sums `v.place.weight * ν_v(P_L) * ∑ j, R_pkt j = mass * Real.log P_L` via `D5Helpers`.
2. **Section 2 · Two-Step Subtuple Exchange `Afford` & Product Tap Decoupling (`eq:D5exchange`)**:
   - `triportal_sub_afford_ext`: two-step `Afford` upgrading `(Q on z_sub) ⊔ (b_pre on z_other)` to
     the full extended prefix `(F_sub on z_sub) ⊔ (F_other on z_other)` with exact gap
     `c.J.mass * ((F_sub.cap + F_other.cap) - (b_pre_sub.cap + b_pre_other.cap) - (Q.cap - b_pre_sub.cap))`.
   - `prod_decouple_finset_taps`: decouples ANY finite sum of mixed linear exact taps on `A.prod B`
     by subtracting exact `Z`-taps `D_Z` via `PortalBridge.hasTapMod_sub_of_exact`.
3. **Section 3 · Global `eq:D5old` Chebotarev Old-Band Echo Lower Bound (`sum_oldEcho_frame_ge`)**:
   - Sums `ReducedDepths.chebotarev_sum_oldEchoAmount` across all `(i, g)` with `dLeafNat i g j l = 1`
     to recover `R_slot pf.F_data (pf.pres.d_leaf j l) * D_old.len / (c_l * e) - err`!
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real Filter Topology NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.Jets
open TwoBand.Jets TwoBand.Height TwoBand.Core
open scoped BigOperators Classical

/-! ## Section 1 · Dilated Period-Band Contact, Mass & Log-Length Identities (`eq:D5prior`) -/

section PriorDilation

lemma period_scale {p : Nat.Primes} {D₀ : Band} (hD₀ : Period p D₀) {c : ℝ} (hc : 0 < c) :
    Period p (D₀.scale c hc) := by
  unfold Period at hD₀ ⊢
  simp only [Band.hi_scale, Band.lo_scale, hD₀]
  ring

lemma scale_pairwise_disjoint {ι : Type*} {D : ι → Band}
    (hdisj : Pairwise fun k₁ k₂ => Disjoint (D k₁ : Set ℝ) (D k₂ : Set ℝ))
    {c : ℝ} (hc : 0 < c) :
    Pairwise fun k₁ k₂ => Disjoint ((D k₁).scale c hc : Set ℝ) ((D k₂).scale c hc : Set ℝ) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro u hu₁ hu₂
  have h1 : u / c ∈ (D k₁ : Set ℝ) := (Band.mem_scale (D k₁) c hc).mp hu₁
  have h2 : u / c ∈ (D k₂ : Set ℝ) := (Band.mem_scale (D k₂) c hc).mp hu₂
  exact Set.disjoint_left.mp (hdisj hne) h1 h2

lemma scale_iUnion_eq {ι : Type*} {D : ι → Band} {D₀ : Band}
    (hunion : (⋃ m : ι, (D m : Set ℝ)) = (D₀ : Set ℝ)) {c : ℝ} (hc : 0 < c) :
    (⋃ m : ι, ((D m).scale c hc : Set ℝ)) = (D₀.scale c hc : Set ℝ) := by
  ext u
  simp only [Set.mem_iUnion]
  have h1 : (∃ m : ι, u ∈ ((D m).scale c hc : Set ℝ)) ↔ ∃ m : ι, u / c ∈ (D m : Set ℝ) := by
    refine exists_congr fun m => Band.mem_scale (D m) c hc
  rw [h1]
  have h2 : (∃ m : ι, u / c ∈ (D m : Set ℝ)) ↔ u / c ∈ (D₀ : Set ℝ) := by
    rw [← Set.mem_iUnion, hunion]
  rw [h2]
  exact (Band.mem_scale D₀ c hc).symm

/-- **Dilated Leaf Contact Sum (`eq:D5prior`):**
for any packet `j : pf.pres.ιP` and leaf `l : Fin pf.pres.D.numLeaves`, summing the dilated
`pairContactSum` weighted by `v.place.weight` over `V_all` equals `C_slot (d_leaf j l) / c_l`! -/
theorem sum_placeWeight_leafContact_dilated_eq {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf)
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
    (instLO : ∀ v, LinearOrder (Fin (S_max v + 1) × Gal(EM spec.base pf.M / ℚ)))
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    let V_all := S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val)
    let c_l := pf.pres.D.leafShare l
    let hc_l := pf.pres.D.leafShare_pos l
    ∑ v ∈ V_all, v.place.weight *
        (∑ m : Fin (K_p v), ((D_k v m).scale c_l hc_l).width *
          @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (instLO v)
            (reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.dLeafNat i g j l) m).slot
            (fun a => ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.dLeafNat i g j l) m).order a : ℝ))) =
      C_slot pf.F_data (pf.pres.d_leaf j l) / c_l := by
  intro V_all c_l hc_l
  have hfactor :
      (∑ v ∈ V_all, v.place.weight *
        (∑ m : Fin (K_p v), ((D_k v m).scale c_l hc_l).width *
          @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (instLO v)
            (reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.dLeafNat i g j l) m).slot
            (fun a => ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.dLeafNat i g j l) m).order a : ℝ)))) =
      (∑ v ∈ V_all, v.place.weight *
        (∑ m : Fin (K_p v), (D_k v m).width *
          @pairContactSum v.resPrime (EM spec.base pf.M) _ _ _ _ _ (instLO v)
            (reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.dLeafNat i g j l) m).slot
            (fun a => ((reqOfProfile (pf := pf) v (pieceAt v) (fun i g => fsp.dLeafNat i g j l) m).order a : ℝ)))) / c_l := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Band.width_scale, div_mul_eq_mul_div]
  rw [hfactor]
  congr 1
  exact sum_placeWeight_pairContactSum_eq_C_slot pf fsp.part fsp.hu_min fsp.hbounds
    (pf.pres.d_leaf j l) (fun i g => fsp.dLeafNat i g j l)
    (fun i g u hu => fsp.hdLeaf_on i g j l u hu) (fun g u hu => fsp.hdLeaf_out g j l u hu)
    S hSP_sub hS_ratio D₀ (fun v _ => hD₀ v) (fun v _ => hD₀_le v) K_p S_max D_k pieceAt
    (fun v _ => hD_disj v) (fun v _ => hD_union v) (fun v _ => hgt_Smax v)
    (fun v _ m s => by have h' := hpieceAt v m s; cases hEq : pieceAt v m s <;> (rw [hEq] at h'; exact h'))
    instLO

/-- **Dilated Leaf Log-Length Sum (`eq:D5prior`):**
at every place `v`, `B_q` for leaf `(j, l)` on the dilated bands `(D_k v m).scale c_l` equals
`B_slot pf.F_data (pf.pres.d_leaf j l)`! -/
theorem sum_len_leafReq_dilated_eq {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M))
    {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (hfold_len : ∀ f : Fin fsp.N_part → ℝ,
      ∑ m : Fin K_p, (D_k m).len * ∑ s : Fin (S_max + 1), (pieceAt m s).elim 0 f =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).len * f i)
    (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) :
    let c_l := pf.pres.D.leafShare l
    let hc_l := pf.pres.D.leafShare_pos l
    ∑ m : Fin K_p,
        (totalOrder (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m) : ℝ) *
          ((D_k m).scale c_l hc_l).len =
      B_slot pf.F_data (pf.pres.d_leaf j l) := by
  intro c_l hc_l
  have htot : ∀ m : Fin K_p,
      (totalOrder (reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.dLeafNat i g j l) m) : ℝ) =
        ∑ s : Fin (S_max + 1), (pieceAt m s).elim (0 : ℝ)
          (fun i => ∑ g : Gal(EM spec.base pf.M / ℚ), (fsp.dLeafNat i g j l : ℝ)) := fun m => by
    unfold totalOrder reqOfProfile
    dsimp only
    rw [Fintype.sum_prod_type, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases hEq : pieceAt m s with
    | none => simp [hEq]
    | some i => simp [hEq]
  simp_rw [htot, Band.len_scale, mul_comm _ (D_k _).len]
  rw [hfold_len (fun i => ∑ g : Gal(EM spec.base pf.M / ℚ), (fsp.dLeafNat i g j l : ℝ))]
  exact (B_slot_eq_sum_len fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
    (pf.pres.d_leaf j l) (fun i g => (fsp.dLeafNat i g j l : ℝ)) fsp.hdisj
    (fun i g u hu => fsp.hdLeaf_on i g j l u hu)
    (fun g u hu => fsp.hdLeaf_out g j l u hu)).symm

/-- **Packet Reciprocal-Mass Sum (`eq:D5prior`):**
at every place `v`, the `R_q` quantity in `PortalBridge.prior_prefix_over_J_afford` for packet
`j : pf.pres.ιP` equals `pf.X.R_pkt j`! -/
theorem sum_width_pktReq_eq_R_pkt {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (v : FinPlace (EM spec.base pf.M))
    {K_p S_max : ℕ} (D_k : Fin K_p → Band)
    (pieceAt : Fin K_p → Fin (S_max + 1) → Option (Fin fsp.N_part))
    (hfold_width : ∀ f : Fin fsp.N_part → ℝ,
      ∑ m : Fin K_p, (D_k m).width *
          ∑ s : Fin (S_max + 1), ((v.resPrime.val : ℝ) ^ s.val)⁻¹ * (pieceAt m s).elim 0 f =
        ∑ i : Fin fsp.N_part, (fsp.part.piece i).width * f i)
    (j : pf.pres.ιP) :
    ∑ m : Fin K_p, (D_k m).width *
        ∑ a : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ),
          ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qPktNat i g j) m).order a : ℝ) *
            ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qPktNat i g j) m).slot a).1)⁻¹ =
      pf.X.R_pkt j := by
  have hinner : ∀ m : Fin K_p,
      (∑ a : Fin (S_max + 1) × Gal(EM spec.base pf.M / ℚ),
        ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qPktNat i g j) m).order a : ℝ) *
          ((v.resPrime.val : ℝ) ^ ((reqOfProfile (pf := pf) v pieceAt (fun i g => fsp.qPktNat i g j) m).slot a).1)⁻¹) =
      ∑ s : Fin (S_max + 1), ((v.resPrime.val : ℝ) ^ s.val)⁻¹ *
        (pieceAt m s).elim (0 : ℝ) (fun i => ∑ g : Gal(EM spec.base pf.M / ℚ), (fsp.qPktNat i g j : ℝ)) := fun m => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [reqOfProfile]
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    cases pieceAt m s with
    | none => simp
    | some i => simp
  simp_rw [hinner]
  rw [hfold_width (fun i => ∑ g : Gal(EM spec.base pf.M / ℚ), (fsp.qPktNat i g j : ℝ)), pf.hX_R_pkt j]
  exact (R_slot_eq_sum_width fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
    (pf.pres.q_pkt j) (fun i g => (fsp.qPktNat i g j : ℝ)) fsp.hdisj
    (fun i g u hu => fsp.hqPkt_on i g j u hu)
    (fun g u hu => fsp.hqPkt_out g j u hu)).symm

/-- **Global Prefix-Modulus Product Formula (`eq:D5prior`):**
summing `v.place.weight * ν_v(P_L) * ∑ j, pf.X.R_pkt j` over `V_all` covering all prime divisors
of `P_L ≠ 0` equals `(∑ j, pf.X.R_pkt j) * Real.log (P_L : ℝ)`! -/
theorem sum_placeWeight_prefix_R_pkt_eq {spec : TwoBandSpec} (pf : PresentedFrame spec)
    (S : Finset Nat.Primes) {P_L : ℕ} (hPL : P_L ≠ 0)
    (hPL_supp : ∀ p : Nat.Primes, p.val ∣ P_L → p ∈ S) :
    let V_all := S.biUnion (fun p : Nat.Primes => pPlaces (EM spec.base pf.M) p.val)
    ∑ v ∈ V_all, v.place.weight *
        ((valDomainOC v.resPrime).val (P_L : OC v.resPrime) * ∑ j : pf.pres.ιP, pf.X.R_pkt j) =
      (∑ j : pf.pres.ιP, pf.X.R_pkt j) * Real.log (P_L : ℝ) := by
  intro V_all
  have h1 : (∑ v ∈ V_all, v.place.weight *
      ((valDomainOC v.resPrime).val (P_L : OC v.resPrime) * ∑ j : pf.pres.ιP, pf.X.R_pkt j)) =
      (∑ j : pf.pres.ιP, pf.X.R_pkt j) *
        ∑ v ∈ V_all, v.place.weight * (valDomainOC v.resPrime).val (P_L : OC v.resPrime) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [h1, sum_placeWeight_valDomainOC_nat_eq_log S V_all rfl hPL hPL_supp]

end PriorDilation

/-! ## Section 2 · Two-Step Subtuple Exchange `Afford` & Product Tap Decoupling (`eq:D5exchange`) -/

section SubtupleExchangeAndDecoupling

variable {K : Type} [Field K] [NumberField K]

/-- **Two-step subtuple upgrade `Afford` (`eq:D5exchange` for augmented packet systems):**
given `Q ≤ F_sub` on `z_sub` (`k_sub` coordinates) and `b_pre_other ≤ F_other` on `z_other`
(`k_other` coordinates), upgrading `Q_sub ⊔ b_pre_other` to `F_sub ⊔ F_other` above floor `d`
costs at most `c.J.mass * ((F_sub.cap + F_other.cap) - (b_pre_sub.cap + b_pre_other.cap) - (Q.cap - b_pre_sub.cap))`! -/
theorem triportal_sub_afford_ext {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    {Y₁ Y₂ : ι → Type} [∀ i, Finite (Y₁ i)] [∀ i, AddCommGroup (Y₁ i)]
    [∀ i, Finite (Y₂ i)] [∀ i, AddCommGroup (Y₂ i)]
    {c : Cut} {g₁ : ∀ i, X i → Y₁ i} {g₂ : ∀ i, X i → Y₂ i}
    (hg₁ : ∀ᶠ i in u, (A i).Typed c.I (g₁ i))
    (hg₂ : ∀ᶠ i in u, (A i).Typed c.I (g₂ i))
    {b_pre_sub Q F_sub : BProbe L c.J Y₁}
    {b_pre_other F_other : BProbe L c.J Y₂}
    (hQF : Q ≤ F_sub) (hboF : b_pre_other ≤ F_other) (d : ℝ) :
    Afford (A := A)
      (((F_sub.raw.shift (up d)).focus c.I 0).read g₁ ⊔
        ((F_other.raw.shift (up d)).focus c.I 0).read g₂)
      (((Q.raw.shift (up d)).focus c.I 0).read g₁ ⊔
        ((b_pre_other.raw.shift (up d)).focus c.I 0).read g₂)
      (c.J.mass * ((F_sub.cap + F_other.cap) - (b_pre_sub.cap + b_pre_other.cap) -
        (Q.cap - b_pre_sub.cap))) := by
  have h1 : Afford (A := A)
      (((F_sub.raw.shift (up d)).focus c.I 0).read g₁)
      (((Q.raw.shift (up d)).focus c.I 0).read g₁)
      (c.J.mass * (F_sub.cap - Q.cap)) :=
    afford_shifted_upgrade hg₁ hQF d
  have h2 : Afford (A := A)
      (((F_other.raw.shift (up d)).focus c.I 0).read g₂)
      (((b_pre_other.raw.shift (up d)).focus c.I 0).read g₂)
      (c.J.mass * (F_other.cap - b_pre_other.cap)) :=
    afford_shifted_upgrade hg₂ hboF d
  have h1' : Afford (A := A)
      (((F_sub.raw.shift (up d)).focus c.I 0).read g₁)
      (((Q.raw.shift (up d)).focus c.I 0).read g₁ ⊔
        ((b_pre_other.raw.shift (up d)).focus c.I 0).read g₂)
      (c.J.mass * (F_sub.cap - Q.cap)) :=
    h1.mono le_rfl le_sup_left
  have h2' : Afford (A := A)
      (((F_other.raw.shift (up d)).focus c.I 0).read g₂)
      (((Q.raw.shift (up d)).focus c.I 0).read g₁ ⊔
        ((b_pre_other.raw.shift (up d)).focus c.I 0).read g₂)
      (c.J.mass * (F_other.cap - b_pre_other.cap)) :=
    h2.mono le_rfl le_sup_right
  have hcomb : Afford (A := A)
      (((F_sub.raw.shift (up d)).focus c.I 0).read g₁ ⊔
        ((F_other.raw.shift (up d)).focus c.I 0).read g₂)
      (((Q.raw.shift (up d)).focus c.I 0).read g₁ ⊔
        ((b_pre_other.raw.shift (up d)).focus c.I 0).read g₂)
      (c.J.mass * (F_sub.cap - Q.cap) + c.J.mass * (F_other.cap - b_pre_other.cap)) := by
    have hstep1 := Afford.attach h1'
    have hstep2 : Afford (A := A)
        (((F_other.raw.shift (up d)).focus c.I 0).read g₂)
        (((F_sub.raw.shift (up d)).focus c.I 0).read g₁ ⊔
          (((Q.raw.shift (up d)).focus c.I 0).read g₁ ⊔
            ((b_pre_other.raw.shift (up d)).focus c.I 0).read g₂))
        (c.J.mass * (F_other.cap - b_pre_other.cap)) :=
      h2'.mono le_rfl le_sup_right
    have htr := (Afford.attach hstep2).trans hstep1
    rw [add_comm]
    exact htr.mono (sup_le (le_sup_of_le_right le_sup_left) le_sup_left) le_rfl
  have hcap : c.J.mass * (F_sub.cap - Q.cap) + c.J.mass * (F_other.cap - b_pre_other.cap) =
      c.J.mass * ((F_sub.cap + F_other.cap) - (b_pre_sub.cap + b_pre_other.cap) -
        (Q.cap - b_pre_sub.cap)) := by ring
  rwa [hcap] at hcomb

/-- **Single-tap decoupling (`eq:D5exchange`):**
over `A.prod B`, if `t_mix.x (a, b) = t_X.x a + t_Z.x b` with the same cut and modulus `t_X.m = t_mix.m`
and `t_Z.m = 0`, then `t_X` (on the `A`-factor) lies below `t_mix ⊔ t_Z` (on `A.prod B`)! -/
theorem prod_decouple_single_tap {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z]
    {A : Env X} {B : Env Z}
    (t_X : Tap K A) (t_Z : Tap K B) (t_mix : Tap K (A.prod B))
    (hcut_Z : t_Z.cut = t_X.cut) (hcut_mix : t_mix.cut = t_X.cut)
    (hm_Z : t_Z.m = 0) (hm_mix : t_mix.m = t_X.m)
    (hadd : ∀ a b, t_mix.x (a, b) = t_X.x a + t_Z.x b)
    (h : ℝ) :
    ((Test.tap t_X h).read L).left (fun _ => B) ≤
      (Test.tap t_mix h).read L ⊔ ((Test.tap t_Z h).read L).right (fun _ => A) := by
  rw [Read.le_iff]
  intro W xz hsees
  have hmix : W.Sees ((Test.tap t_mix h).read L) xz :=
    (Read.le_iff.mp le_sup_left) W xz hsees
  have hZ : W.Sees (((Test.tap t_Z h).read L).right (fun _ => A)) xz :=
    (Read.le_iff.mp le_sup_right) W xz hsees
  rw [Read.left, World.sees_comap (Eventually.of_forall fun _ => Env.local_fst)]
  rw [Read.right, World.sees_comap (Eventually.of_forall fun _ => Env.local_snd)] at hZ
  rw [Test.read_tap, Tap.read, World.sees_tapMod t_mix.typed] at hmix
  rw [Test.read_tap, Tap.read, World.sees_tapMod t_Z.typed] at hZ
  rw [Test.read_tap, Tap.read, World.sees_tapMod t_X.typed]
  refine ⟨hsees.assigns, hsees.assigns.map (Eventually.of_forall fun _ => Env.local_fst), ?_⟩
  have hmix' : W.HasTapMod t_X.cut h t_X.m
      ((fun i w => t_X.x (xz i w).1) + (fun i w => t_Z.x (xz i w).2)) := by
    have hfun : (fun i w => t_mix.x (xz i w)) =
        (fun i w => t_X.x (xz i w).1) + (fun i w => t_Z.x (xz i w).2) := by
      funext i w
      exact hadd (xz i w).1 (xz i w).2
    rw [← hfun, ← hcut_mix, ← hm_mix]
    exact hmix.2
  have hZ' : W.HasTapMod t_X.cut h 0 (fun i w => t_Z.x (xz i w).2) := by
    rw [← hcut_Z, ← hm_Z]
    exact hZ.2.2
  exact hasTapMod_sub_of_exact hmix' hZ'

/-- **Finite-family tap decoupling (`eq:D5exchange`):**
for any finite family of mixed taps `t_mix i = t_X i + t_Z i` (all difference + flag rows),
`((∑ i, Test.tap (t_X i) (h i)).read L).left ≤ (∑ i, Test.tap (t_mix i) (h i)).read L ⊔ D_Z.right`
whenever `D_Z` supplies every `Test.tap (t_Z i) (h i)`! -/
theorem prod_decouple_finset_taps {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z]
    {A : Env X} {B : Env Z} {ι : Type*} [Fintype ι]
    (t_X : ι → Tap K A) (t_Z : ι → Tap K B) (t_mix : ι → Tap K (A.prod B))
    (h : ι → ℝ)
    (hcut_Z : ∀ i, (t_Z i).cut = (t_X i).cut)
    (hcut_mix : ∀ i, (t_mix i).cut = (t_X i).cut)
    (hm_Z : ∀ i, (t_Z i).m = 0)
    (hm_mix : ∀ i, (t_mix i).m = (t_X i).m)
    (hadd : ∀ i a b, (t_mix i).x (a, b) = (t_X i).x a + (t_Z i).x b)
    (D_Z : Read L.series (fun _ => B))
    (hD_Z : ∀ i, (Test.tap (t_Z i) (h i)).read L ≤ D_Z) :
    ((∑ i : ι, Test.tap (t_X i) (h i)).read L).left (fun _ => B) ≤
      (∑ i : ι, Test.tap (t_mix i) (h i)).read L ⊔ D_Z.right (fun _ => A) := by
  rw [Test.read_sum, Test.read_sum, Read.left,
    Read.comap_finset_sup (Eventually.of_forall fun _ => Env.local_fst)]
  refine Finset.sup_le fun i _ => ?_
  have hsingle := prod_decouple_single_tap L (t_X i) (t_Z i) (t_mix i)
    (hcut_Z i) (hcut_mix i) (hm_Z i) (hm_mix i) (hadd i) (h i)
  refine hsingle.trans (sup_le_sup ?_ ?_)
  · exact Finset.le_sup (f := fun j : ι => (Test.tap (t_mix j) (h j)).read L) (Finset.mem_univ i)
  · rw [Read.right, Read.right]
    exact Read.comap_mono (Eventually.of_forall fun _ => Env.local_snd) (hD_Z i)

end SubtupleExchangeAndDecoupling

/-! ## Section 3 · Global `eq:D5old` Chebotarev Old-Band Echo Lower Bound -/

section OldEchoFrameBound

/-- **Global `eq:D5old` Chebotarev echo lower bound on `PresentedFrame`:**
summing `frobWeight (EM spec.base pf.M) (g_old * g⁻¹) p * oldEchoAmount ((fsp.part.piece i).scale c_l) κ D_old p`
over all `p ∈ S_1` and active `(i, g)` with `fsp.dLeafNat i g j l = 1` recovers
`R_slot pf.F_data (pf.pres.d_leaf j l) * D_old.len / (c_l * e)` minus an explicit Chebotarev error! -/
theorem sum_oldEcho_frame_ge {spec : TwoBandSpec} {pf : PresentedFrame spec}
    (fsp : FrameSlotPartition pf) (hCheb : ChebotarevResult (EM spec.base pf.M)) :
    ∃ C_echo > (0 : ℝ),
      ∀ (j : pf.pres.ιP) (l : Fin pf.pres.D.numLeaves) (g_old : Gal(EM spec.base pf.M / ℚ))
        (D_old : Band) {κ : ℝ}, 0 < κ → ∀ (S_1 : Finset Nat.Primes),
        let c_l := pf.pres.D.leafShare l
        let hc_l := pf.pres.D.leafShare_pos l
        2 ≤ D_old.lo / (κ * (c_l * fsp.u_max)) →
        (∀ p : Nat.Primes, D_old.lo / (κ * (c_l * fsp.u_max)) < (p.val : ℝ) →
          (p.val : ℝ) < D_old.hi / (κ * (c_l * fsp.u_min)) → p ∈ S_1) →
        R_slot pf.F_data (pf.pres.d_leaf j l) * D_old.len / (c_l * (Fintype.card pf.F_data.G : ℝ)) -
            (C_echo * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * (c_l * fsp.u_max)))))) *
              (R_slot pf.F_data (pf.pres.d_leaf j l) / c_l) ≤
          ∑ p ∈ S_1, ∑ i : Fin fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
            if fsp.dLeafNat i g j l = 1 then
              frobWeight (EM spec.base pf.M) (g_old * g⁻¹) p *
                oldEchoAmount ((fsp.part.piece i).scale c_l hc_l) κ D_old p
            else 0 := by
  have hex : ∀ φ : Gal(EM spec.base pf.M / ℚ), ∃ C > (0 : ℝ),
      ∀ (I_nom D_old : Band) {κ : ℝ}, 0 < κ → ∀ (S : Finset Nat.Primes),
        2 ≤ D_old.lo / (κ * I_nom.hi) →
        (∀ p : Nat.Primes, D_old.lo / (κ * I_nom.hi) < (p.val : ℝ) →
          (p.val : ℝ) < D_old.hi / (κ * I_nom.lo) → p ∈ S) →
        (D_old.len / (Module.finrank ℚ (EM spec.base pf.M) : ℝ) -
          C * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * I_nom.hi))))) * I_nom.width ≤
          ∑ p ∈ S, frobWeight (EM spec.base pf.M) φ p * oldEchoAmount I_nom κ D_old p :=
    fun φ => chebotarev_sum_oldEchoAmount hCheb φ
  choose C_φ hC_φ_pos hC_φ_spec using hex
  let C_echo : ℝ := 1 + ∑ φ : Gal(EM spec.base pf.M / ℚ), C_φ φ
  have hC_echo_pos : 0 < C_echo := by
    have hnn : 0 ≤ ∑ φ : Gal(EM spec.base pf.M / ℚ), C_φ φ :=
      Finset.sum_nonneg fun φ _ => (hC_φ_pos φ).le
    linarith
  have hC_le : ∀ φ : Gal(EM spec.base pf.M / ℚ), C_φ φ ≤ C_echo := fun φ => by
    have h1 := Finset.single_le_sum (f := C_φ) (fun ψ _ => (hC_φ_pos ψ).le) (Finset.mem_univ φ)
    linarith
  have hdeg : (Module.finrank ℚ (EM spec.base pf.M) : ℝ) = (Fintype.card pf.F_data.G : ℝ) := by
    exact_mod_cast finrank_EM_eq_card_G pf
  refine ⟨C_echo, hC_echo_pos, fun j l g_old D_old {κ} hκ S_1 hA2 hS_cov => ?_⟩
  let c_l : ℝ := pf.pres.D.leafShare l
  let hc_l : 0 < c_l := pf.pres.D.leafShare_pos l
  -- Swap `∑ p ∈ S_1` inside `∑ i, ∑ g`!
  have hswap :
      (∑ p ∈ S_1, ∑ i : Fin fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
        if fsp.dLeafNat i g j l = 1 then
          frobWeight (EM spec.base pf.M) (g_old * g⁻¹) p *
            oldEchoAmount ((fsp.part.piece i).scale c_l hc_l) κ D_old p
        else 0) =
      ∑ i : Fin fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
        if fsp.dLeafNat i g j l = 1 then
          ∑ p ∈ S_1, frobWeight (EM spec.base pf.M) (g_old * g⁻¹) p *
            oldEchoAmount ((fsp.part.piece i).scale c_l hc_l) κ D_old p
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h1 : fsp.dLeafNat i g j l = 1
    · simp [h1]
    · simp [h1]
  rw [hswap]
  -- Lower bound each active `(i, g)` term using `hC_φ_spec`!
  have hterm : ∀ (i : Fin fsp.N_part) (g : Gal(EM spec.base pf.M / ℚ)),
      (D_old.len / (Fintype.card pf.F_data.G : ℝ) -
          C_echo * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * (c_l * fsp.u_max)))))) *
        (((fsp.part.piece i).width / c_l) * (fsp.dLeafNat i g j l : ℝ)) ≤
      if fsp.dLeafNat i g j l = 1 then
        ∑ p ∈ S_1, frobWeight (EM spec.base pf.M) (g_old * g⁻¹) p *
          oldEchoAmount ((fsp.part.piece i).scale c_l hc_l) κ D_old p
      else 0 := by
    intro i g
    have hle1 := fsp.hdLeaf_le i g j l
    by_cases h1 : fsp.dLeafNat i g j l = 1
    · rw [ite_eq_left h1, h1, Nat.cast_one, mul_one]
      let I_nom : Band := (fsp.part.piece i).scale c_l hc_l
      have hhi_le : I_nom.hi ≤ c_l * fsp.u_max :=
        mul_le_mul_of_nonneg_left (fsp.hbounds i).2 hc_l.le
      have hlo_ge : c_l * fsp.u_min ≤ I_nom.lo :=
        mul_le_mul_of_nonneg_left (fsp.hbounds i).1 hc_l.le
      have hA_le : D_old.lo / (κ * (c_l * fsp.u_max)) ≤ D_old.lo / (κ * I_nom.hi) :=
        div_le_div_of_nonneg_left D_old.pos.le (mul_pos hκ I_nom.hi_pos)
          (mul_le_mul_of_nonneg_left hhi_le hκ.le)
      have hB_le : D_old.hi / (κ * I_nom.lo) ≤ D_old.hi / (κ * (c_l * fsp.u_min)) :=
        div_le_div_of_nonneg_left D_old.hi_pos.le (mul_pos hκ (mul_pos hc_l fsp.hu_min))
          (mul_le_mul_of_nonneg_left hlo_ge hκ.le)
      have hch := hC_φ_spec (g_old * g⁻¹) I_nom D_old hκ S_1 (hA2.trans hA_le)
        (fun p hp1 hp2 => hS_cov p (hA_le.trans_lt hp1) (hp2.trans_le hB_le))
      rw [hdeg, Band.width_scale] at hch
      have herr_le :
          C_φ (g_old * g⁻¹) * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * I_nom.hi)))) ≤
          C_echo * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * (c_l * fsp.u_max))))) := by
        have hexp_le :
            Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * I_nom.hi)))) ≤
            Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * (c_l * fsp.u_max))))) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt ?_)
            (neg_nonpos.mpr hCheb.c_pos.le))
          exact Real.log_le_log (by linarith) hA_le
        calc C_φ (g_old * g⁻¹) * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * I_nom.hi))))
            ≤ C_echo * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * I_nom.hi)))) :=
              mul_le_mul_of_nonneg_right (hC_le _) (Real.exp_pos _).le
          _ ≤ C_echo * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * (c_l * fsp.u_max))))) :=
              mul_le_mul_of_nonneg_left hexp_le hC_echo_pos.le
      have hw_nn : 0 ≤ (fsp.part.piece i).width / c_l :=
        div_nonneg (fsp.part.piece i).width_pos.le hc_l.le
      exact (mul_le_mul_of_nonneg_right (by linarith) hw_nn).trans hch
    · have h0 : fsp.dLeafNat i g j l = 0 := by omega
      rw [ite_eq_right h1, h0, Nat.cast_zero, mul_zero, mul_zero]
  have hsum_ge := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hterm i g
  -- Evaluate the LHS sum = `(D_old.len / e - err) * (R_slot d_leaf / c_l)`!
  have hR_eq : ∑ i : Fin fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
      ((fsp.part.piece i).width / c_l) * (fsp.dLeafNat i g j l : ℝ) =
      R_slot pf.F_data (pf.pres.d_leaf j l) / c_l := by
    rw [R_slot_eq_sum_width fsp.part (galEMEquivF spec.base pf.hM_prime pf.hM_odd pf.hM_unram)
      (pf.pres.d_leaf j l) (fun i g => (fsp.dLeafNat i g j l : ℝ)) fsp.hdisj
      (fun i g u hu => fsp.hdLeaf_on i g j l u hu) (fun g u hu => fsp.hdLeaf_out g j l u hu)]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, div_mul_eq_mul_div]
  have hLHS :
      (∑ i : Fin fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
        (D_old.len / (Fintype.card pf.F_data.G : ℝ) -
            C_echo * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * (c_l * fsp.u_max)))))) *
          (((fsp.part.piece i).width / c_l) * (fsp.dLeafNat i g j l : ℝ))) =
      R_slot pf.F_data (pf.pres.d_leaf j l) * D_old.len / (c_l * (Fintype.card pf.F_data.G : ℝ)) -
        (C_echo * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * (c_l * fsp.u_max)))))) *
          (R_slot pf.F_data (pf.pres.d_leaf j l) / c_l) := by
    have hpull : (∑ i : Fin fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
        (D_old.len / (Fintype.card pf.F_data.G : ℝ) -
            C_echo * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * (c_l * fsp.u_max)))))) *
          (((fsp.part.piece i).width / c_l) * (fsp.dLeafNat i g j l : ℝ))) =
        (D_old.len / (Fintype.card pf.F_data.G : ℝ) -
            C_echo * Real.exp (-hCheb.c * Real.sqrt (Real.log (D_old.lo / (κ * (c_l * fsp.u_max)))))) *
          ∑ i : Fin fsp.N_part, ∑ g : Gal(EM spec.base pf.M / ℚ),
            ((fsp.part.piece i).width / c_l) * (fsp.dLeafNat i g j l : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hpull, hR_eq]
    ring
  rw [hLHS] at hsum_ge
  exact hsum_ge

end OldEchoFrameBound

end TwoBand.Volume
