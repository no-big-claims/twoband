import OAI.NumberTheory.Beal.JetBounds.Extraction
import OAI.NumberTheory.Beal.ProbeCalculus.Residue
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound
import TwoBand.Volume.ReducedDepths

/-!
# M3.8 · Portal Overlap, Prior Prefix, Old-Echo, and Decoupling `BProbe`/`World` Bridges (§8.5)

Standalone probe-calculus and `World`/`Afford` bridges connecting `TwoBand.Jets.PortalOverlap`
(`prop_B2_part1`, `thm_B4_triportal`) and `TwoBand.Volume.ReducedDepths` (`oldEcho_afford`,
`bprobe_afford_over`, `prod_exchange_warm_lower`) directly to `ScaledModel` readings for
`TwoBand.Volume.CalibratedGraphs`:

1. **Section 1 · `Gets` Supply & Subgroup Subtraction for `thm_B4_triportal`**:
   - `gets_sub` / `gets_add`: additive/subtractive subgroup rule (`spectral-main.tex` §P3, L13424),
   - `gets_downTuple_tap`: prefix taps modulo `Q_mod` supply `(BProbe.tap H).pull (downTuple h_dvd)`,
   - `gets_triportal_M`: floor-zero arbitrary-order jets supply `M` above floor `d`,
   - `gets_triportal_A0`: difference-form & flag-row taps supply `A_0`,
   - `gets_triportal_sub`: `(b_pre ⊔ M)` on `X'` + `(b_pre ⊔ A_0)` on `X' + Z'` supplies `Q` on `Z'`.
2. **Section 2 · Extended-Prefix Sandwich & Shifted-Probe `Afford` (`eq:D5exchange`)**:
   - `triportal_b_pre_le_Q` & `triportal_Q_le_extPrefix`: `b_pre ≤ Q ≤ b_pre_ext`,
   - `cap_downTuple_tap` & `cap_down_tap`: exact capacities of pulled `BProbe.tap H`,
   - `afford_shifted_upgrade`: `Afford` between shifted/focused `Q ≤ F` with exact cost `c.J.mass * (F.cap - Q.cap)`.
3. **Section 3 · Prior Leaf-Marker & Prefix `Afford` (`eq:D5prior`)**:
   - `prior_J_afford` & `prior_prefix_over_J_afford`: direct `Afford` forms of `prop_B2_part1`.
4. **Section 4 · Multi-Marker `oldEcho` `Afford` & Tap Decoupling (`eq:D5old`, `eq:D5exchange`)**:
   - `oldEcho_finset_afford`: finite-family Frobenius echo saving over current + old markers,
   - `hasTapMod_sub_of_exact`: subtracting an exact `Z`-tap from a mixed `(X + Z)`-tap.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Volume

open Real Filter NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.SpectralBound
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.FlagOverlap
open TwoBand.Jets
open scoped Classical BigOperators

/-! ## Section 1 · `Gets` Supply & Subgroup Subtraction for `thm_B4_triportal` -/

section TriportalGets

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}

/-- Subgroup subtraction rule (`spectral-main.tex` L13424): `Gets` is closed under subtraction. -/
theorem gets_sub {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {c : Cut} {d : ℝ} {P : BProbe L c.J X} {x y : W.Val X}
    (hx : Gets W c d P x) (hy : Gets W c d P y) :
    Gets W c d P (x - y) :=
  World.Has.sub hx hy

/-- Subgroup addition rule: `Gets` is closed under addition. -/
theorem gets_add {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {c : Cut} {d : ℝ} {P : BProbe L c.J X} {x y : W.Val X}
    (hx : Gets W c d P x) (hy : Gets W c d P y) :
    Gets W c d P (x + y) :=
  World.Has.add hx hy

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
lemma reduceTuple_add {α : Type} (N : ℕ) (x y : α → W.Val (fun _ => 𝓞 K)) :
    reduceTuple N W (fun a => x a + y a) = reduceTuple N W x + reduceTuple N W y := by
  funext i w a
  simp only [reduceTuple, Pi.add_apply, map_add]

omit [NumberField K] in
lemma reduceTuple_sub {α : Type} (N : ℕ) (x y : α → W.Val (fun _ => 𝓞 K)) :
    reduceTuple N W (fun a => x a - y a) = reduceTuple N W x - reduceTuple N W y := by
  funext i w a
  simp only [reduceTuple, Pi.sub_apply, map_sub]

/-- Prefix taps modulo `Q_mod` at height `d + H` supply `(BProbe.tap H).pull (downTuple h_dvd)`
on `reduceTuple N_mod W x`. -/
theorem gets_downTuple_tap {α : Type} [Finite α]
    {c : Cut} {d H : ℝ} (hd : 0 ≤ d) (hH : 0 ≤ H)
    {Q_mod N_mod : ℕ} [NeZero Q_mod] [NeZero N_mod] (h_dvd : Q_mod ∣ N_mod)
    {x : α → W.Val (fun _ => 𝓞 K)}
    (hbasal : ∀ a : α, W.HasTapMod c d 0 (x a))
    (hpre : ∀ a : α, W.HasTapMod c (d + H) Q_mod (x a)) :
    Gets W c d ((BProbe.tap H).pull (downTuple (K := K) (α := α) h_dvd))
      (reduceTuple N_mod W x) := by
  rw [gets_pull hd (basal hbasal N_mod)]
  have hcomp : (fun i w => downTuple (K := K) (α := α) h_dvd i (reduceTuple N_mod W x i w)) =
      reduceTuple Q_mod W x := by
    funext i w a
    exact reduce_modO h_dvd (x a i w)
  rw [hcomp]
  unfold Gets
  rw [raw_tap hH, Probe.shift_tap, add_comm, ← up_add]
  change W.Has (Probe.mask c.J 0 (up (d + H)) : Probe L c.I (fun _ => α → ModO K Q_mod))
    (reduceTuple Q_mod W x)
  rw [World.has_mask_pi (X := fun _ _ => ModO K Q_mod) c.le _]
  intro a
  exact (hpre a).hasResidue (N := Q_mod) (P := Probe.tap (up (d + H))) dvd_rfl le_rfl

/-- On any `ScaledModel v κ` with realized `buildFrame Z b hκ`, arbitrary-order floor-zero jets
supplied at height `d + H` on each `(D_k m)` supply the `M` probe of `thm_B4_triportal` above floor `d`. -/
theorem gets_triportal_M [IsGalois ℚ K]
    {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ)
    (b : Budget v.resPrime) {W : World Z.series} {c : Cut}
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    {k r : ℕ}
    {α_ki : ι_p → Fin k → Type*} [∀ m i, Fintype (α_ki m i)]
    (req_i : ∀ (m : ι_p) (i : Fin k), LocalReq v.resPrime K (α_ki m i) 1)
    (P m' : ℕ) [NeZero P] [NeZero m'] (hd_b : v.resPrime.val ^ b.n ∣ m')
    {d H : ℝ} (hd : 0 ≤ d) (hH : 0 ≤ H)
    (hle_dH : ∀ m : ι_p, (D_k m).hi * (d + H) ≤ b.energy)
    {x : Fin (k + r) → W.Val (fun _ => 𝓞 K)}
    (hbasal : ∀ a : Fin (k + r), W.HasTapMod c d 0 (x a))
    (hjets : ∀ (i : Fin k) (m : ι_p) (a : α_ki m i), 0 < (req_i m i).order a →
      W.Supplies c
        ((buildFrame Z b hκ).jet c.J ((req_i m i).slot a) ((req_i m i).order a)
          (Strip.rect b (D_k m) (d + H)))
        ((buildFrame Z b hκ).push W (x (Fin.castAdd r i)))) :
    let J_p (i : Fin k) : BProbe Z.series c.J (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun m : ι_p =>
        (Finset.univ.filter fun a : α_ki m i => 0 < (req_i m i).order a).sup fun a =>
          ((buildFrame Z b hκ).jet c.J ((req_i m i).slot a) ((req_i m i).order a)
            (Strip.rect b (D_k m) H)).pull (fun j => (Build.lit Z b j).toAddMonoidHom)
    let M : BProbe Z.series c.J (fun _ => Fin (k + r) → ModO K (P * m')) :=
      (Finset.univ.sup fun i : Fin k =>
        (J_p i).pull (fun _ => Pi.evalAddMonoidHom _ (Fin.castAdd r i))).pull
        (downTuple (hd_b.trans (dvd_mul_left m' P)))
    Gets W c d M (reduceTuple (P * m') W x) := by
  intro J_p M
  dsimp only [M]
  rw [gets_pull hd (basal hbasal (P * m'))]
  have hcomp : (fun n w => downTuple (hd_b.trans (dvd_mul_left m' P)) n
      (reduceTuple (P * m') W x n w)) = reduceTuple (v.resPrime.val ^ b.n) W x := by
    funext n w a
    exact reduce_modO (hd_b.trans (dvd_mul_left m' P)) (x a n w)
  rw [hcomp]
  have hbot := basal hbasal (v.resPrime.val ^ b.n)
  refine gets_all hbot fun i _ => ?_
  rw [gets_pull hd hbot]
  have hbot_i : Gets W c d ⊥ (fun n w => modO (v.resPrime.val ^ b.n) (x (Fin.castAdd r i) n w)) :=
    gets_bot.mpr ((hbasal (Fin.castAdd r i)).send_exact fun _ => (modO _).toAddMonoidHom)
  change Gets W c d (J_p i) (fun n w => modO (v.resPrime.val ^ b.n) (x (Fin.castAdd r i) n w))
  dsimp only [J_p]
  refine gets_all hbot_i fun m _ => gets_all hbot_i fun a ha => ?_
  have ha_pos : 0 < (req_i m i).order a := (Finset.mem_filter.mp ha).2
  refine (gets_pull hd hbot_i).mpr ?_
  change Gets W c d _ ((buildFrame Z b hκ).push W (x (Fin.castAdd r i)))
  have hbot_push : Gets W c d ⊥ ((buildFrame Z b hκ).push W (x (Fin.castAdd r i))) :=
    gets_bot.mpr ((hbasal (Fin.castAdd r i)).send_exact fun n => ((buildFrame Z b hκ).global n).toAddMonoidHom)
  refine (gets_cool hd hbot_push (hjets i m a ha_pos)).mono ?_
  rw [(buildFrame Z b hκ).jet_cool _ _ _ _ hd]
  have hflat : (Strip.rect b (D_k m) (d + H)).Flat (D_k m) (d + H) :=
    Strip.rect_flat (b := b) (D := D_k m) (add_nonneg hd hH) (hle_dH m)
  obtain ⟨ho, hc⟩ := (Strip.le_rect (b := b) (D := D_k m) hH).mp le_rfl
  refine (buildFrame Z b hκ).jet_mono _ _ _ (ho.le fun u hu => (hc u ((D_k m).mem_pos hu)).trans ?_)
  rw [(Strip.rect b (D_k m) (d + H)).cool_apply hd, hflat.of_mem hu, add_sub_cancel_left]
  exact le_max_right ..

/-- Difference-form taps at height `d + U` and flag-row taps at height `d + w' j` supply the
`A_0` probe of `thm_B4_triportal` above floor `d`. -/
theorem gets_triportal_A0 {c : Cut} {k r : ℕ}
    (L_row : Fin k → Fin r → 𝓞 K) (F_v : Matrix (Fin r) (Fin r) (𝓞 K))
    (N : ℕ) [NeZero N]
    {d U : ℝ} (hd : 0 ≤ d) (hU : 0 ≤ U)
    (w' : Fin r → ℝ) (hw' : ∀ j : Fin r, 0 ≤ w' j)
    {x : Fin (k + r) → W.Val (fun _ => 𝓞 K)}
    (hbasal : ∀ a : Fin (k + r), W.HasTapMod c d 0 (x a))
    (hdiff : ∀ i : Fin k, W.HasTapMod c (d + U) 0
      (fun n w => x (Fin.castAdd r i) n w - ∑ j : Fin r, L_row i j * x (Fin.natAdd k j) n w))
    (hflag : ∀ j : Fin r, W.HasTapMod c (d + w' j) 0
      (fun n w => ∑ l : Fin r, F_v j l * x (Fin.natAdd k l) n w)) :
    let w_all : Fin (k + r) → ℝ := Fin.addCases (fun _ => U) w'
    let A_0 : BProbe L c.J (fun _ => Fin (k + r) → ModO K N) :=
      (Finset.univ.sup fun a : Fin (k + r) =>
        (BProbe.tap (w_all a)).pull (fun _ => Pi.evalAddMonoidHom _ a)).pull
        (fun _ => portalCoord L_row F_v N)
    Gets W c d A_0 (reduceTuple N W x) := by
  intro w_all A_0
  dsimp only [A_0]
  rw [gets_pull hd (basal hbasal N)]
  let y : Fin (k + r) → W.Val (fun _ => 𝓞 K) :=
    Fin.addCases (motive := fun _ => W.Val (fun _ => 𝓞 K))
      (fun i n w => x (Fin.castAdd r i) n w - ∑ j : Fin r, L_row i j * x (Fin.natAdd k j) n w)
      (fun j n w => ∑ l : Fin r, F_v j l * x (Fin.natAdd k l) n w)
  have hportal_eq : (fun n w => portalCoord L_row F_v N (reduceTuple N W x n w)) =
      reduceTuple N W y := by
    funext n w a
    refine Fin.addCases (motive := fun a =>
        portalCoord L_row F_v N (reduceTuple N W x n w) a = reduceTuple N W y n w a)
      (fun i => ?_) (fun j => ?_) a
    · rw [portalCoord_castAdd]
      simp only [reduceTuple, y, Fin.addCases_left, map_sub, map_sum, map_mul]
    · rw [portalCoord_natAdd]
      simp only [reduceTuple, y, Fin.addCases_right, map_sum, map_mul]
  rw [hportal_eq]
  have hy_basal : ∀ a : Fin (k + r), W.HasTapMod c d 0 (y a) := fun a =>
    Fin.addCases (motive := fun a => W.HasTapMod c d 0 (y a))
      (fun i => by
        simp only [y, Fin.addCases_left]
        exact (hdiff i).mono (by linarith))
      (fun j => by
        simp only [y, Fin.addCases_right]
        exact (hflag j).mono (by linarith [hw' j])) a
  have hbot_y := basal hy_basal N
  refine gets_all hbot_y fun a _ => ?_
  rw [gets_pull hd hbot_y]
  refine Fin.addCases (motive := fun a =>
      Gets W c d (BProbe.tap (w_all a))
        (fun i w => Pi.evalAddMonoidHom (fun _ => ModO K N) a (reduceTuple N W y i w)))
    (fun i => ?_) (fun j => ?_) a
  · dsimp only [w_all]
    rw [Fin.addCases_left]
    have hfn : (fun i_1 w =>
        Pi.evalAddMonoidHom (fun _ => ModO K N) (Fin.castAdd r i) (reduceTuple N W y i_1 w)) =
        fun n w => (modO N).toAddMonoidHom
          (x (Fin.castAdd r i) n w - ∑ j : Fin r, L_row i j * x (Fin.natAdd k j) n w) := by
      funext n w
      simp only [Pi.evalAddMonoidHom_apply, reduceTuple, y, Fin.addCases_left]
      rfl
    rw [hfn]
    unfold Gets
    rw [raw_tap hU, Probe.shift_tap, add_comm, ← up_add]
    exact (hdiff i).send_exact fun _ => (modO N).toAddMonoidHom
  · dsimp only [w_all]
    rw [Fin.addCases_right]
    have hfn : (fun i_1 w =>
        Pi.evalAddMonoidHom (fun _ => ModO K N) (Fin.natAdd k j) (reduceTuple N W y i_1 w)) =
        fun n w => (modO N).toAddMonoidHom (∑ l : Fin r, F_v j l * x (Fin.natAdd k l) n w) := by
      funext n w
      simp only [Pi.evalAddMonoidHom_apply, reduceTuple, y, Fin.addCases_right]
      rfl
    rw [hfn]
    unfold Gets
    rw [raw_tap (hw' j), Probe.shift_tap, add_comm, ← up_add]
    exact (hflag j).send_exact fun _ => (modO N).toAddMonoidHom

/-- **Common-probe extraction on `Z'` by subgroup subtraction (`spectral-main.tex` L13422–13426):**
if `X'` satisfies `Gets W c d (b_pre ⊔ M)` and `X' + Z'` satisfies `Gets W c d (b_pre ⊔ A_0)`,
then `Z'` satisfies `Gets W c d (((b_pre ⊔ M) ⊓ (b_pre ⊔ A_0)) ⊓ (b_pre ⊔ T_ext))`! -/
theorem gets_triportal_sub {α : Type} [Finite α] {c : Cut} {d : ℝ} {N : ℕ} [NeZero N]
    (b_pre M A_0 T_ext : BProbe L c.J (fun _ => α → ModO K N))
    {x z : α → W.Val (fun _ => 𝓞 K)}
    (hx : Gets W c d (b_pre ⊔ M) (reduceTuple N W x))
    (hxz : Gets W c d (b_pre ⊔ A_0) (reduceTuple N W (fun a => x a + z a))) :
    Gets W c d (((b_pre ⊔ M) ⊓ (b_pre ⊔ A_0)) ⊓ (b_pre ⊔ T_ext)) (reduceTuple N W z) := by
  let Q := ((b_pre ⊔ M) ⊓ (b_pre ⊔ A_0)) ⊓ (b_pre ⊔ T_ext)
  have hQ_x : Gets W c d Q (reduceTuple N W x) :=
    hx.mono (inf_le_left.trans inf_le_left)
  have hQ_xz : Gets W c d Q (reduceTuple N W (fun a => x a + z a)) :=
    hxz.mono (inf_le_left.trans inf_le_right)
  have hsub : reduceTuple N W (fun a => x a + z a) - reduceTuple N W x = reduceTuple N W z := by
    rw [reduceTuple_add, add_sub_cancel_left]
  rw [← hsub]
  exact gets_sub hQ_xz hQ_x

end TriportalGets

/-! ## Section 2 · Extended-Prefix Sandwich & Shifted-Probe `Afford` (`eq:D5exchange`) -/

section ExtendedPrefix

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma downTuple_comp {α : Type} {d₁ d₂ d₃ : ℕ}
    (h₁₂ : d₁ ∣ d₂) (h₂₃ : d₂ ∣ d₃) (i : ι) :
    (downTuple (K := K) (α := α) h₁₂ i).comp (downTuple h₂₃ i) =
      downTuple (h₁₂.trans h₂₃) i := by
  ext x a
  obtain ⟨y, hy⟩ := modO_surjective (x a)
  change reduce h₁₂ (reduce h₂₃ (x a)) = reduce (h₁₂.trans h₂₃) (x a)
  rw [← hy, reduce_modO, reduce_modO, reduce_modO]

/-- Pull of a `BProbe.tap` through a coarser divisor lies below a finer-divisor `BProbe.tap`
at any equal or greater height. -/
theorem downTuple_tap_le {α : Type} [Finite α] {I : Sector}
    {d₁ d₂ m : ℕ} [NeZero d₁] [NeZero d₂] [NeZero m]
    (h₁₂ : d₁ ∣ d₂) (h₂m : d₂ ∣ m) {U H : ℝ} (hU : 0 ≤ U) (hUH : U ≤ H) :
    (BProbe.tap (L := L) (I := I) U).pull (downTuple (K := K) (α := α) (h₁₂.trans h₂m)) ≤
      (BProbe.tap H).pull (downTuple (K := K) (α := α) h₂m) := by
  have hcomp :
      (BProbe.tap (L := L) (I := I) U).pull (downTuple (K := K) (α := α) (h₁₂.trans h₂m)) =
      ((BProbe.tap U).pull (downTuple (K := K) (α := α) h₁₂)).pull
        (downTuple (K := K) (α := α) h₂m) := by
    rw [pull_pull]
    exact pull_congr _ (Eventually.of_forall fun i x =>
      congrArg (fun f => f x) (downTuple_comp h₁₂ h₂m i).symm)
  rw [hcomp]
  refine pull_mono _ ?_
  have h1 : (BProbe.tap (L := L) (I := I) U).pull (downTuple (K := K) (α := α) h₁₂) ≤
      BProbe.tap U := by
    change ((BProbe.tap U).pull (downTuple h₁₂)).raw ≤ (BProbe.tap U).raw
    rw [raw_pull, raw_tap hU]
    refine Probe.le_iff.mpr fun W x hx => ?_
    rw [World.has_pull]
    have htap := World.has_tap.mp hx
    rw [max_eq_left hU] at htap
    refine ⟨hx.mono (Probe.tap_mono (by simp [hU])), World.has_tap.mpr ⟨htap.1.map _, htap.2.map _⟩⟩
  exact h1.trans (BProbe.tap_mono hUH)

/-- The triportal probe `Q` satisfies `b_pre ≤ Q ≤ b_pre_ext` for any extended prefix modulus
`P_ext` with `P * p^l ∣ P_ext` and `P_ext ∣ P * m'`. -/
theorem triportal_sandwich {α : Type} [Finite α] {I : Sector}
    {P m' P_ext p_pow : ℕ} [NeZero P] [NeZero m'] [NeZero P_ext] [NeZero p_pow]
    (hl_div : p_pow ∣ m') (hPl_ext : P * p_pow ∣ P_ext) (hExt_m : P_ext ∣ P * m')
    (M A_0 : BProbe L I (fun _ => α → ModO K (P * m')))
    {U H : ℝ} (hU : 0 ≤ U) (hUH : U ≤ H) :
    let b_pre : BProbe L I (fun _ => α → ModO K (P * m')) :=
      (BProbe.tap H).pull (downTuple (dvd_mul_right P m'))
    let T_ext : BProbe L I (fun _ => α → ModO K (P * m')) :=
      (BProbe.tap U).pull (downTuple (mul_dvd_mul_left P hl_div))
    let Q : BProbe L I (fun _ => α → ModO K (P * m')) :=
      ((b_pre ⊔ M) ⊓ (b_pre ⊔ A_0)) ⊓ (b_pre ⊔ T_ext)
    let b_pre_ext : BProbe L I (fun _ => α → ModO K (P * m')) :=
      (BProbe.tap H).pull (downTuple hExt_m)
    b_pre ≤ Q ∧ Q ≤ b_pre_ext := by
  intro b_pre T_ext Q b_pre_ext
  have hP_ext : P ∣ P_ext := (dvd_mul_right P p_pow).trans hPl_ext
  refine ⟨le_inf (le_inf le_sup_left le_sup_left) le_sup_left, inf_le_right.trans (sup_le ?_ ?_)⟩
  · exact downTuple_tap_le hP_ext hExt_m (hU.trans hUH) le_rfl
  · exact downTuple_tap_le hPl_ext hExt_m hU hUH

/-- Exact capacity of `(BProbe.tap H).pull (downTuple h_dvd)` on `α → ModO K m`. -/
theorem cap_downTuple_tap {α : Type} [Fintype α] {I : Sector}
    {d m : ℕ} [NeZero d] [NeZero m] (h_dvd : d ∣ m) {H : ℝ} (hH : 0 ≤ H) :
    ((BProbe.tap (L := L) (I := I) H).pull (downTuple (K := K) (α := α) h_dvd)).cap =
      H * (Fintype.card α : ℝ) * (Module.finrank ℚ K : ℝ) * Real.log (d : ℝ) := by
  rw [cap_pull _ _ (surj_downTuple h_dvd)]
  have h1 : (BProbe.tap (L := L) (I := I) H : BProbe L I (fun _ => α → ModO K d)).cap =
      H * Real.log (Nat.card (α → ModO K d) : ℝ) := by
    have hlen := (BProbe.tap (L := L) (I := I) H : BProbe L I (fun _ => α → ModO K d)).len_raw
    rw [raw_tap hH, Probe.len_tap, Asymptotic.mk_const, I.dot_up] at hlen
    have hc : I.mass * H * Real.log (Nat.card (α → ModO K d) : ℝ) =
        I.mass * (BProbe.tap (L := L) (I := I) H : BProbe L I (fun _ => α → ModO K d)).cap :=
      le_antisymm (Asymptotic.const_le.mp hlen.le) (Asymptotic.const_le.mp hlen.ge)
    exact mul_left_cancel₀ I.mass_pos.ne' (by linarith)
  rw [h1, Nat.card_fun, ModO.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow,
    Nat.card_eq_fintype_card]
  ring

/-- Exact capacity of `(BProbe.tap H).pull (down h_dvd)` on a single `ModO K m`. -/
theorem cap_down_tap {I : Sector}
    {d m : ℕ} [NeZero d] [NeZero m] (h_dvd : d ∣ m) {H : ℝ} (hH : 0 ≤ H) :
    ((BProbe.tap (L := L) (I := I) H).pull (down (K := K) h_dvd)).cap =
      H * (Module.finrank ℚ K : ℝ) * Real.log (d : ℝ) := by
  have hsurj : ∀ᶠ i : ι in u, Function.Surjective (down (K := K) h_dvd i) :=
    Eventually.of_forall fun _ y => by
      obtain ⟨x, rfl⟩ := modO_surjective y
      exact ⟨modO m x, reduce_modO h_dvd x⟩
  rw [cap_pull _ _ hsurj]
  have h1 : (BProbe.tap (L := L) (I := I) H : BProbe L I (fun _ => ModO K d)).cap =
      H * Real.log (Nat.card (ModO K d) : ℝ) := by
    have hlen := (BProbe.tap (L := L) (I := I) H : BProbe L I (fun _ => ModO K d)).len_raw
    rw [raw_tap hH, Probe.len_tap, Asymptotic.mk_const, I.dot_up] at hlen
    have hc : I.mass * H * Real.log (Nat.card (ModO K d) : ℝ) =
        I.mass * (BProbe.tap (L := L) (I := I) H : BProbe L I (fun _ => ModO K d)).cap :=
      le_antisymm (Asymptotic.const_le.mp hlen.le) (Asymptotic.const_le.mp hlen.ge)
    exact mul_left_cancel₀ I.mass_pos.ne' (by linarith)
  rw [h1, ModO.card, Nat.cast_pow, Real.log_pow]
  ring

/-- Shifted-and-focused `BProbe` upgrade bound (`eq:D5exchange` core):
for `Q ≤ F : BProbe L c.J Y` and any shift `d : ℝ`, upgrading from `Q` to `F` above floor `d`
costs at most `c.J.mass * (F.cap - Q.cap)`! -/
theorem afford_shifted_upgrade {X Y : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {c : Cut} {g : ∀ i, X i → Y i}
    (hg : ∀ᶠ i in u, (A i).Typed c.I (g i))
    {Q F : BProbe L c.J Y} (hQF : Q ≤ F) (d : ℝ) :
    Afford (A := A) (((F.raw.shift (up d)).focus c.I 0).read g)
      (((Q.raw.shift (up d)).focus c.I 0).read g)
      (c.J.mass * (F.cap - Q.cap)) := by
  unfold Afford
  refine (Probe.read_ub hg _ _).weaken ?_
  rw [Probe.defect_focus _ _ _ c.le,
    Probe.defect_of_ge (Probe.shift_le_shift_iff.mpr hQF),
    Probe.len_shift, Probe.len_shift, add_sub_add_right_eq_sub,
    BProbe.len_raw F, BProbe.len_raw Q, ← map_sub, ← mul_sub]

end ExtendedPrefix

/-! ## Section 3 · Prior Leaf-Marker & Prefix `Afford` (`eq:D5prior`) -/

section PriorAfford

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-- Direct `Afford` form of `prop_B2_part1` at `P = 1`:
reading the order-`req_k` marker join `J` from scratch costs at most `I.mass * (H * B_q - C_q)`! -/
theorem prior_J_afford {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ)
    (b : Budget v.resPrime) (I : Sector)
    {D₀ : Band} (hD₀ : Period v.resPrime D₀)
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ k ∈ (Finset.univ : Finset ι_p), (D_k k : Set ℝ)) = (D₀ : Set ℝ))
    {α_k : ι_p → Type*} [∀ k, Fintype (α_k k)] [∀ k, LinearOrder (α_k k)]
    (req_k : ∀ k : ι_p, LocalReq v.resPrime K (α_k k) 1)
    (hInd_k : ∀ k : ι_p, (req_k k).Indep)
    (hrow_k : ∀ k a, (req_k k).row a 0 = 1)
    (m' : ℕ) [NeZero m'] (hd : v.resPrime.val ^ b.n ∣ m')
    {H : ℝ} (hH : 0 < H) (hle_H : D₀.hi * H ≤ b.energy)
    (hprec : ∀ k : ι_p, ∀ a : α_k k, 0 < (req_k k).order a →
      ((req_k k).slot a).1 ≤ b.shifts ∧ 2 * (req_k k).order a ≤ b.n ∧
      ∃ n : ℕ, (req_k k).order a + n - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((req_k k).slot a).1 * ((D_k k).hi * H) ≤ (n : ℝ) * Real.log v.resPrime.val)
    (hstab : ∀ k : ι_p,
      pairContactSum (p := v.resPrime) (K := K) (req_k k).slot (fun a => ((req_k k).order a : ℝ)) <
        (D_k k).lo * H)
    {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    {g : ∀ i, X i → ModO K m'} (hg : ∀ᶠ i in Z.U, (A i).Typed I (g i)) :
    let J_p : BProbe Z.series I (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun k : ι_p =>
        (Finset.univ.filter fun a : α_k k => 0 < (req_k k).order a).sup fun a =>
          ((buildFrame Z b hκ).jet I ((req_k k).slot a) ((req_k k).order a) (Strip.rect b (D_k k) H)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)
    let J : BProbe Z.series I (fun _ => ModO K m') := J_p.pull (down hd)
    let B_q : ℝ := ∑ k : ι_p, (totalOrder (req_k k) : ℝ) * (D_k k).len
    let C_q : ℝ := ∑ k : ι_p, (D_k k).width *
      pairContactSum (p := v.resPrime) (K := K) (req_k k).slot (fun a => ((req_k k).order a : ℝ))
    Afford (A := A) (J.raw.read g) ⊥ (I.mass * (H * B_q - C_q)) := by
  intro J_p J B_q C_q
  have hB2 := prop_B2_part1 Z hκ b I hD₀ D_k hD_disj hD_union req_k hInd_k hrow_k 1 m' hd hH
    hle_H hprec (fun k => by
      simpa only [Nat.cast_one, (valDomainOC v.resPrime).val_one, zero_mul, add_zero] using hstab k)
  have h1m : 1 * m' = m' := one_mul m'
  have hcap_eq : J.cap = H * B_q - C_q := by
    have hP1 := hB2.1
    simp only [Nat.cast_one, (valDomainOC v.resPrime).val_one, zero_mul, sub_zero] at hP1
    -- For `P = 1`, `mulBy 1 = id` and `1 * m' = m'`.
    have hmul1 : ∀ᶠ (j : Z.ι) in Z.U, ∀ (x : ModO K (1 * m')),
        mulBy (K := K) (1 : 𝓞 K) j x = AddMonoidHom.id _ x :=
      Eventually.of_forall fun _ x => by simp [mulBy]
    have hJ1 : ((J_p.pull (down (hd.trans (dvd_mul_left m' 1)))).pull
        (mulBy (1 : 𝓞 K))).cap = J.cap := by
      have hid : (J_p.pull (down (hd.trans (dvd_mul_left m' 1)))).pull (mulBy (1 : 𝓞 K)) =
          J_p.pull (down (hd.trans (dvd_mul_left m' 1))) := by
        rw [pull_congr _ hmul1, pull_id]
      rw [hid]
      have hsurj1 : ∀ᶠ i : Z.ι in Z.U, Function.Surjective (down (K := K) hd i) :=
        Eventually.of_forall fun _ y => by
          obtain ⟨x, rfl⟩ := modO_surjective y
          exact ⟨modO m' x, reduce_modO hd x⟩
      have hsurj2 : ∀ᶠ i : Z.ι in Z.U,
          Function.Surjective (down (K := K) (hd.trans (dvd_mul_left m' 1)) i) :=
        Eventually.of_forall fun _ y => by
          obtain ⟨x, rfl⟩ := modO_surjective y
          exact ⟨modO (1 * m') x, reduce_modO (hd.trans (dvd_mul_left m' 1)) x⟩
      rw [cap_pull _ _ hsurj2, cap_pull _ _ hsurj1]
    rw [← hJ1, hP1]
  rw [← hcap_eq]
  exact bprobe_afford_base hg J

/-- Direct incremental `Afford` form of `prop_B2_part1` for adding a prefix tap `b_pre` modulo `P`
over the marker join `J`:
`Afford (b_pre.raw.read g) (J.raw.read g) (I.mass * (H * [K : ℚ] * log P - ν_v(P) * R_q))`! -/
theorem prior_prefix_over_J_afford {v : FinPlace K} {κ : ℝ} (Z : ScaledModel v κ) [Z.WindowLaws]
    (hκ : 0 < κ) (b : Budget v.resPrime) (I : Sector)
    {D₀ : Band} (hD₀ : Period v.resPrime D₀)
    {ι_p : Type*} [Fintype ι_p] (D_k : ι_p → Band)
    (hD_disj : Pairwise fun k₁ k₂ => Disjoint (D_k k₁ : Set ℝ) (D_k k₂ : Set ℝ))
    (hD_union : (⋃ k ∈ (Finset.univ : Finset ι_p), (D_k k : Set ℝ)) = (D₀ : Set ℝ))
    {α_k : ι_p → Type*} [∀ k, Fintype (α_k k)] [∀ k, LinearOrder (α_k k)]
    (req_k : ∀ k : ι_p, LocalReq v.resPrime K (α_k k) 1)
    (hInd_k : ∀ k : ι_p, (req_k k).Indep)
    (hrow_k : ∀ k a, (req_k k).row a 0 = 1)
    (P m' : ℕ) [NeZero P] [NeZero m'] (hd : v.resPrime.val ^ b.n ∣ m')
    {H : ℝ} (hH : 0 < H) (hle_H : D₀.hi * H ≤ b.energy)
    (hprec : ∀ k : ι_p, ∀ a : α_k k, 0 < (req_k k).order a →
      ((req_k k).slot a).1 ≤ b.shifts ∧ 2 * (req_k k).order a ≤ b.n ∧
      ∃ n : ℕ, (req_k k).order a + n - 1 ≤ b.n ∧
        (v.resPrime.val : ℝ) ^ ((req_k k).slot a).1 * ((D_k k).hi * H) ≤ (n : ℝ) * Real.log v.resPrime.val)
    (hstab : ∀ k : ι_p,
      pairContactSum (p := v.resPrime) (K := K) (req_k k).slot (fun a => ((req_k k).order a : ℝ)) +
        (valDomainOC v.resPrime).val (P : OC v.resPrime) *
          ∑ a : α_k k, ((req_k k).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_k k).slot a).1)⁻¹ <
        (D_k k).lo * H)
    {X : Z.ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    {g : ∀ i, X i → ModO K (P * m')} (hg : ∀ᶠ i in Z.U, (A i).Typed I (g i)) :
    let J_p : BProbe Z.series I (fun _ => ModO K (v.resPrime.val ^ b.n)) :=
      Finset.univ.sup fun k : ι_p =>
        (Finset.univ.filter fun a : α_k k => 0 < (req_k k).order a).sup fun a =>
          ((buildFrame Z b hκ).jet I ((req_k k).slot a) ((req_k k).order a) (Strip.rect b (D_k k) H)).pull
            (fun j => (Build.lit Z b j).toAddMonoidHom)
    let J : BProbe Z.series I (fun _ => ModO K (P * m')) :=
      J_p.pull (down (hd.trans (dvd_mul_left m' P)))
    let b_pre : BProbe Z.series I (fun _ => ModO K (P * m')) :=
      (BProbe.tap H).pull (down (dvd_mul_right P m'))
    let R_q : ℝ := ∑ k : ι_p, (D_k k).width *
      ∑ a : α_k k, ((req_k k).order a : ℝ) * ((v.resPrime.val : ℝ) ^ ((req_k k).slot a).1)⁻¹
    Afford (A := A) (b_pre.raw.read g) (J.raw.read g)
      (I.mass * (H * (Module.finrank ℚ K : ℝ) * Real.log (P : ℝ) -
        (valDomainOC v.resPrime).val (P : OC v.resPrime) * R_q)) := by
  intro J_p J b_pre R_q
  have : NeZero (P * m') := ⟨mul_ne_zero (NeZero.ne P) (NeZero.ne m')⟩
  have hB2 := (prop_B2_part1 Z hκ b I hD₀ D_k hD_disj hD_union req_k hInd_k hrow_k P m' hd hH
    hle_H hprec hstab).2
  have hb_cap : b_pre.cap = H * (Module.finrank ℚ K : ℝ) * Real.log (P : ℝ) :=
    cap_down_tap (L := Z.series) (I := I) (dvd_mul_right P m') hH.le
  rw [← hb_cap, ← hB2]
  exact bprobe_afford_over hg J b_pre

end PriorAfford

/-! ## Section 4 · Multi-Marker `oldEcho` `Afford` & Tap Decoupling (`eq:D5old`, `eq:D5exchange`) -/

section OldEchoAndDecoupling

/-- **Multi-marker Frobenius echo `Afford` plan (`eq:D5old` lab core):**
at an unramified finite place `v | p`, reading a finite family of current markers `w_curr` first
and then adding a finite family of old markers `w_old` (where each `o` matches a current marker
`match_c o` with `w_old.x = frob v • w_curr.x` and `w_old.cut = w_curr.cut`) saves at least
`∑ o, (w_old o).cut.J.mass * oldEchoAmount (I_nom (match_c o)) κ (D_old o) v.resPrime`! -/
theorem oldEcho_finset_afford [Profiles] {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {v : FinPlace K} {κ : ℝ} (hκ : 0 < κ) (hu : v.abv (NumberField.discr K) = 1)
    (L : ScaledModel v κ) [L.WindowLaws]
    {X ιC ιO : Type} [Finite X] [Nonempty X] [Fintype ιC] [Fintype ιO] {A : Env X}
    (w_curr : ιC → Win K A) (I_nom I_curr : ιC → Band)
    (hsub_curr : ∀ i r, r ∈ (I_nom i).scale κ hκ → r ∈ I_curr i)
    (w_old : ιO → Win K A) (D_old D_old_en : ιO → Band)
    (hsub_old : ∀ o r, r ∈ D_old o → r ∈ D_old_en o)
    (match_c : ιO → ιC)
    (hcut : ∀ o, (w_old o).cut = (w_curr (match_c o)).cut)
    (hfrob : ∀ o x, (w_old o).x x = frob v • (w_curr (match_c o)).x x)
    {h : ℝ} (hh_pos : 0 ≤ h)
    (hh : ∀ o, oldEchoDepth (I_nom (match_c o)).lo v.resPrime ≤ h) :
    Afford (A := fun _ => A)
      ((Finset.univ.sup fun i : ιC => (w_curr i).read L (I_curr i) h 0) ⊔
       (Finset.univ.sup fun o : ιO => (w_old o).read L (D_old_en o) h 0)) ⊥
      ((∑ i : ιC, (w_curr i).cut.J.mass * ((I_curr i).len * h)) +
       (∑ o : ιO, (w_old o).cut.J.mass *
         ((D_old_en o).len * h - oldEchoAmount (I_nom (match_c o)) κ (D_old o) v.resPrime))) := by
  let R_curr : Read L.series (fun _ => A) :=
    Finset.univ.sup fun i : ιC => (w_curr i).read L (I_curr i) h 0
  let R_old : Read L.series (fun _ => A) :=
    Finset.univ.sup fun o : ιO => (w_old o).read L (D_old_en o) h 0
  have hcurr : Afford R_curr ⊥ (∑ i : ιC, (w_curr i).cut.J.mass * ((I_curr i).len * h)) := by
    refine Afford.sum fun i => ?_
    unfold Afford
    simpa only [zero_mul, add_zero] using Win.read_ub_bot L (w_curr i) hh_pos le_rfl
  have hold : Afford R_old R_curr
      (∑ o : ιO, (w_old o).cut.J.mass *
        ((D_old_en o).len * h - oldEchoAmount (I_nom (match_c o)) κ (D_old o) v.resPrime)) := by
    refine Afford.sum fun o => ?_
    refine (oldEcho_afford hκ hu L (w_curr (match_c o)) (w_old o) (hcut o) (hfrob o)
      (I_nom (match_c o)) (I_curr (match_c o)) (D_old o) (D_old_en o)
      (hsub_curr (match_c o)) (hsub_old o) hh_pos (hh o)).mono le_rfl ?_
    exact Finset.le_sup (f := fun i : ιC => (w_curr i).read L (I_curr i) h 0)
      (Finset.mem_univ (match_c o))
  rw [add_comm, sup_comm]
  exact (Afford.attach hold).trans hcurr

/-- Subtracting an exact `Z`-tap from a mixed `(X + Z)`-tap (`eq:D5exchange` decoupling helper):
if `W` has a tap of `x + z` modulo `m` at height `h` and an exact tap of `z` at height `h`,
then `W` has a tap of `x` modulo `m` at height `h`! -/
theorem hasTapMod_sub_of_exact {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
    {K : Type} [Field K] [NumberField K] {c : Cut} {h : ℝ} {m : ℕ}
    {x z : W.Val (fun _ => 𝓞 K)}
    (hxz : W.HasTapMod c h m (x + z)) (hz : W.HasTapMod c h 0 z) :
    W.HasTapMod c h m x := by
  have hz_m : W.HasTapMod c h m z := hz.dvd (dvd_zero m)
  have hsub := hxz.sub hz_m
  rwa [add_sub_cancel_right] at hsub

end OldEchoAndDecoupling

end TwoBand.Volume
