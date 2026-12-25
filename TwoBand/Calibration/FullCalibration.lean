import TwoBand.Calibration.CalibratedPacket
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound
import OAI.NumberTheory.Beal.ProbeCalculus.Raise
import OAI.NumberTheory.Beal.ProbeCalculus.ReadRaise
import OAI.NumberTheory.Beal.ScaledModel.ProfileClosure
import OAI.NumberTheory.Beal.WindowPrice.Local

/-!
# Full output calibration (`lem:C4-full`), prior saturation (`thm:C(2)`),
# and marker jet supply on finished states (`thm:C(1)`)

This module connects `TwoBand.Calibration.TreeShadow` (`prop_C1_raw_system`, `lem_C1_marker`,
`lem_C1_marker_primed`) with `TwoBand.Calibration.CalibratedPacket` (`HasPacketComparison`,
`ProgramBounds`, `CorrectedRoute`) to prove:
1. `background_net_ge_of_sameTaps`, `background_net_le_of_labs`, `shadowChain_exists_pi`, and
   `family_of_runs`,
2. Exact upper bound on `before R T ⊔ literal/prefix outputs` via `Read.cost_raise` and
   `Win.raise_read`,
3. `rootQuotToModO` surjection from `TreeAlphabet.RootQuot n` onto `Fin q → ModO K P_L`
   whenever `P_L ∣ D ^ (n * tree.denom)`,
4. `lem_C4_full_quantitative`, `lem_C4_full`, and `prior_saturation` (`u = 0`, `thm:C(2)`),
5. Marker tracking through `finishAt`, pattern jet supply `lem_C1_marker_finished` and
   `lem_C1_marker_finished_primed` (`thm:C(1)`), filler jet supply `filler_jet_supply`, and
   exact nominal length decomposition `nominalLength_one_level_decomp`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

namespace TwoBand.Calibration.FullCalibration

open Real NumberField Finset Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Width OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open TwoBand.Calibration TwoBand.Calibration.Period TwoBand.Calibration.Period.Schedule
open TwoBand.Calibration.Period.Schedule.CorrectedRoute
open scoped BigOperators Classical Matrix

local notation "eK" => Module.finrank ℚ

/-! ## Section 1 · Background transfer with `SameTaps` and product shadow chains -/

section BackgroundTransfer

variable {K : Type} [Field K] [NumberField K]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}

/-- Cold lower bound transfer using `P.C_transfer'` (which restricts to labs satisfying
`L.testPrice.SameTaps P.C`, so `Segre.saturated` is available inside every lab). -/
theorem background_net_ge_of_sameTaps [Profiles] (P : System K) {R : Background A}
    (hR : R.Approx K) {m : Test K A} {D : ℝ}
    (h : ∀ L : ScaledModel P.v₀ 0, L.testPrice.SameTaps P.C →
      Asymptotic.const L.U D ≤ (m.read L ⊔ R.read L.series).cost - (R.read L.series).cost) :
    D ≤ R.net P.C m := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  obtain ⟨a, ha⟩ := hR _ he
  have ht : D ≤ P.C.cost (m + a) - P.C.cost a + ε / 2 := by
    transfer_price P.C_transfer'
    intro L
    have hL := h L.val L.property
    rw [← Background.const_net hR L.val m, Asymptotic.const_le] at hL
    have hcl := (abs_le.mp (Background.net_close L.val.testPrice_at ha m)).2
    linarith only [hL, hcl]
  have hclP := (abs_le.mp (Background.net_close P.C_transfer ha m)).1
  linarith only [ht, hclP]

/-- Upper bound transfer for `Background.net` from all labs `L : ScaledModel v κ`. -/
theorem background_net_le_of_labs [Profiles] {v : FinPlace K} {κ : ℝ} {b : TestPrice K}
    (hb : b.At v κ) {R : Background A} (hR : R.Approx K) {m : Test K A} {E : ℝ}
    (h : ∀ L : ScaledModel v κ,
      (m.read L ⊔ R.read L.series).cost - (R.read L.series).cost ≤ Asymptotic.const L.U E) :
    R.net b m ≤ E := by
  have htr := Background.transfer hb hR (Background.approx_empty (A := A))
    (m := m) (n := 0) (D := 0) (E := E) (fun L => by
      have hL := h L
      rw [Background.empty, Test.read_zero, sup_bot_eq, Read.cost_bot, sub_self, map_zero,
        add_zero, zero_add]
      exact hL)
  have h0 : (Background.empty A).net b 0 = 0 := by simp [Background.net]
  linarith only [htr, h0]

end BackgroundTransfer

section ProductShadow

set_option maxHeartbeats 800000 in
/-- Combine independent `ShadowChain`s `c j` over independent base environments `A j` into a
single `ShadowChain` over `Env.pi A` with exact `Env.IsIso` and exact `Finset.univ.sup` read. -/
theorem shadowChain_exists_pi {J : Type} [Fintype J] {X Aux : J → Type}
    [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    [∀ j, Finite (Aux j)] [∀ j, Nonempty (Aux j)]
    {A : ∀ j, Env (X j)} {auxEnv : ∀ j, Env (Aux j)}
    (c : ∀ j, ShadowChain (A j) (Aux j) (auxEnv j)) :
    ∃ (U : Type) (_ : Finite U) (_ : Nonempty U) (E : Env U)
      (D : ShadowChain (Env.pi A) U E) (e : U ≃ ∀ j, Aux j),
      D.seed = ∑ j, (c j).seed ∧
      D.err = ∑ j, (c j).err ∧
      E.IsIso (Env.pi auxEnv) e ∧
      ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
        D.read L s = Finset.univ.sup fun j : J =>
          ((c j).read L s).comap (B := fun _ => (Env.pi A).prod E)
            (fun _ z => (z.1 j, e z.2 j)) := by
  suffices ∀ (t : Finset J),
      ∃ (U : Type) (_ : Finite U) (_ : Nonempty U) (E : Env U)
        (D : ShadowChain (Env.pi A) U E) (e : U ≃ ∀ j : ↥t, Aux j.1),
        D.seed = ∑ j ∈ t, (c j).seed ∧
        D.err = ∑ j ∈ t, (c j).err ∧
        E.IsIso (Env.pi fun j : ↥t => auxEnv j.1) e ∧
        ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
          D.read L s = t.attach.sup fun j : ↥t =>
            ((c j.1).read L s).comap (B := fun _ => (Env.pi A).prod E)
              (fun _ z => (z.1 j.1, e z.2 j)) by
    obtain ⟨U, hU, nU, E, D, e₀, hseed, herr, hiso, hread⟩ := this Finset.univ
    let e : U ≃ ∀ j, Aux j :=
      { toFun := fun u j => e₀ u ⟨j, Finset.mem_univ j⟩
        invFun := fun f => e₀.symm fun j => f j.1
        left_inv := fun u => by simp
        right_inv := fun f => by funext j; simp }
    refine ⟨U, hU, nU, E, D, e, hseed, herr, ?_, ?_⟩
    · intro I x y
      rw [hiso I x y]
      exact ⟨fun h j => h ⟨j, Finset.mem_univ j⟩, fun h j => h j.1⟩
    · intro ι u L s
      rw [hread L s]
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun j _ => ?_
        exact Finset.le_sup (f := fun j : J =>
          ((c j).read L s).comap (B := fun _ => (Env.pi A).prod E) (fun _ z => (z.1 j, e z.2 j)))
          (Finset.mem_univ j.1)
      · refine Finset.sup_le fun j _ => ?_
        exact Finset.le_sup (f := fun j : ↥(Finset.univ : Finset J) =>
          ((c j.1).read L s).comap (B := fun _ => (Env.pi A).prod E) (fun _ z => (z.1 j.1, e₀ z.2 j)))
          (Finset.mem_attach _ ⟨j, Finset.mem_univ j⟩)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    let e0 : Unit ≃ ∀ j : ↥(∅ : Finset J), Aux j.1 :=
      { toFun := fun _ j => False.elim (Finset.notMem_empty j.1 j.2)
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun f => funext fun j => False.elim (Finset.notMem_empty j.1 j.2) }
    refine ⟨Unit, inferInstance, inferInstance, Env.atom TreeAngle.allSec Unit,
      ShadowChain.nil, e0, by simp [ShadowChain.seed], by simp [ShadowChain.err], ?_, ?_⟩
    · intro I x y
      exact ⟨fun _ j => False.elim (Finset.notMem_empty j.1 j.2), fun _ _ => rfl⟩
    · intro ι u L s
      simp [ShadowChain.read]
  | @insert j t hj ih =>
    obtain ⟨V, hV, nV, E', D', e', hseed', herr', hiso', hread'⟩ := ih
    have hloc_j : (Env.pi A).Local (A j) (fun x => x j) := fun _ _ _ h => h j
    let cj_pull := (c j).pullback (B := Env.pi A) hloc_j
    obtain ⟨U, hU, nU, E, D, eprod, hseed, herr, hiso_p, hread_p⟩ := cj_pull.exists_prod D'
    let jt : Finset J := insert j t
    let e : U ≃ ∀ k : ↥jt, Aux k.1 :=
      { toFun := fun u k =>
          if h : k.1 = j then h ▸ (eprod u).1
          else e' (eprod u).2 ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩
        invFun := fun f => eprod.symm (f ⟨j, Finset.mem_insert_self j t⟩,
          e'.symm fun k => f ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
        left_inv := fun u => by
          apply eprod.injective
          simp only [Equiv.apply_symm_apply]
          refine Prod.ext (by simp) ?_
          apply e'.injective
          simp only [Equiv.apply_symm_apply]
          funext k
          have hne : k.1 ≠ j := fun he => hj (he ▸ k.2)
          simp [hne]
        right_inv := fun f => by
          funext k
          by_cases h : k.1 = j
          · cases k with
            | mk kv hkv =>
              dsimp only at h
              subst h
              simp
          · simp [h] }
    have he_j (u : U) : e u ⟨j, Finset.mem_insert_self j t⟩ = (eprod u).1 := by
      simp [e]
    have he_t (u : U) (k : ↥t) :
        e u ⟨k.1, Finset.mem_insert_of_mem k.2⟩ = e' (eprod u).2 k := by
      have hne : k.1 ≠ j := fun he => hj (he ▸ k.2)
      simp [e, hne]
    refine ⟨U, hU, nU, E, D, e, ?_, ?_, ?_, ?_⟩
    · rw [hseed, ShadowChain.pullback_seed, hseed', Finset.sum_insert hj]
    · rw [herr, ShadowChain.pullback_err, herr', Finset.sum_insert hj]
    · intro I x y
      rw [hiso_p I x y]
      constructor
      · intro ⟨h1, h2⟩ k
        cases k with
        | mk kv hkv =>
          by_cases hk : kv = j
          · subst hk
            simpa [he_j] using h1
          · have hk' : kv ∈ t := (Finset.mem_insert.mp hkv).resolve_left hk
            have h2k := (hiso' I (eprod x).2 (eprod y).2).mp h2 ⟨kv, hk'⟩
            simpa [he_t x ⟨kv, hk'⟩, he_t y ⟨kv, hk'⟩] using h2k
      · intro h
        refine ⟨by simpa [he_j] using h ⟨j, Finset.mem_insert_self j t⟩,
          (hiso' I (eprod x).2 (eprod y).2).mpr fun k => ?_⟩
        simpa [he_t] using h ⟨k.1, Finset.mem_insert_of_mem k.2⟩
    · intro ι u L s
      have hloc_p1 : ((Env.pi A).prod E).Local ((Env.pi A).prod (auxEnv j))
          (fun z => (z.1, (eprod z.2).1)) :=
        fun I x y h => ⟨h.1, ((hiso_p I x.2 y.2).mp h.2).1⟩
      have hloc_p2 : ((Env.pi A).prod E).Local ((Env.pi A).prod E')
          (fun z => (z.1, (eprod z.2).2)) :=
        fun I x y h => ⟨h.1, ((hiso_p I x.2 y.2).mp h.2).2⟩
      have hloc_pull : ((Env.pi A).prod (auxEnv j)).Local ((A j).prod (auxEnv j))
          (fun z => (z.1 j, z.2)) :=
        fun _ _ _ h => ⟨h.1 j, h.2⟩
      rw [hread_p L s, ShadowChain.pullback_read, hread' L s,
        Read.comap_comap (.of_forall fun _ => hloc_pull) (.of_forall fun _ => hloc_p1),
        Read.comap_finset_sup (.of_forall fun _ => hloc_p2)]
      refine le_antisymm ?_ ?_
      · refine sup_le ?_ (Finset.sup_le fun k _ => ?_)
        · have hterm := Finset.le_sup (s := jt.attach)
            (f := fun k : ↥jt => ((c k.1).read L s).comap
              (B := fun _ => (Env.pi A).prod E) (fun _ z => (z.1 k.1, e z.2 k)))
            (Finset.mem_attach _ ⟨j, Finset.mem_insert_self j t⟩)
          simpa only [Function.comp_def, he_j] using hterm
        · have hloc_k : ((Env.pi A).prod E').Local ((A k.1).prod (auxEnv k.1))
              (fun z => (z.1 k.1, e' z.2 k)) :=
            fun I x y h => ⟨h.1 k.1, (hiso' I x.2 y.2).mp h.2 k⟩
          rw [Read.comap_comap (.of_forall fun _ => hloc_k) (.of_forall fun _ => hloc_p2)]
          have hterm := Finset.le_sup (s := jt.attach)
            (f := fun k : ↥jt => ((c k.1).read L s).comap
              (B := fun _ => (Env.pi A).prod E) (fun _ z => (z.1 k.1, e z.2 k)))
            (Finset.mem_attach _ ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
          simpa only [Function.comp_def, he_t] using hterm
      · refine Finset.sup_le fun k _ => ?_
        cases k with
        | mk kv hkv =>
          by_cases hk : kv = j
          · subst hk
            refine le_sup_of_le_left ?_
            simpa only [Function.comp_def, he_j] using (le_rfl : ((c kv).read L s).comap
              (B := fun _ => (Env.pi A).prod E) (fun _ z => (z.1 kv, (eprod z.2).1)) ≤ _)
          · have hk' : kv ∈ t := (Finset.mem_insert.mp hkv).resolve_left hk
            refine le_sup_of_le_right ?_
            have hterm := Finset.le_sup (s := t.attach)
              (f := fun m : ↥t => (((c m.1).read L s).comap
                (B := fun _ => (Env.pi A).prod E') (fun _ z => (z.1 m.1, e' z.2 m))).comap
                (B := fun _ => (Env.pi A).prod E) (fun _ z => (z.1, (eprod z.2).2)))
              (Finset.mem_attach _ ⟨kv, hk'⟩)
            have hloc_k : ((Env.pi A).prod E').Local ((A kv).prod (auxEnv kv))
                (fun z => (z.1 kv, e' z.2 ⟨kv, hk'⟩)) :=
              fun I x y h => ⟨h.1 kv, (hiso' I x.2 y.2).mp h.2 ⟨kv, hk'⟩⟩
            rw [Read.comap_comap (.of_forall fun _ => hloc_k) (.of_forall fun _ => hloc_p2)] at hterm
            simpa only [Function.comp_def, he_t _ ⟨kv, hk'⟩] using hterm

/-- Pullback of `IsTreeShadow` along a local map `hf : B.Local A f`. -/
theorem isTreeShadow_pullback {K X Y : Type} [Field K]
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {f : Y → X} (hf : B.Local A f)
    {q : ℕ} [NeZero q] {δ : 𝓞 K}
    {t : GateTree} {η : ℝ} {sec : Sector} {ta : TreeAngle t η sec}
    {H : ℝ} {leaf : (p : LeafPath t) → X → BatchRing K q δ}
    {Aux : Type} [Finite Aux] [Nonempty Aux] {auxEnv : Env Aux}
    {ch : ShadowChain A Aux auxEnv} {out : X × Aux → BatchRing K q δ}
    (hts : IsTreeShadow A δ ta H leaf ch out) :
    IsTreeShadow B δ ta H (fun p y => leaf p (f y))
      (ch.pullback (B := B) hf) (fun z => out (f z.1, z.2)) := by
  induction hts with
  | leaf ta H leaf hleaf =>
    exact .leaf ta H (fun p y => leaf p (f y)) (hleaf.comp hf)
  | @node l r η a hη tl tr hall H leaf AuxL AuxR Aux _ _ _ _ _ _ auxEnvL auxEnvR auxEnv
      chL chR ch outL outR out sl sr projL projR hout hseesL hseesR htap ihl ihr =>
    have hloc (E : Env Aux) : (B.prod E).Local (A.prod E) (fun z => (f z.1, z.2)) :=
      fun _ _ _ h => ⟨hf h.1, h.2⟩
    refine .node a hη hall H (fun p y => leaf p (f y)) ihl ihr projL projR
      (hout.comp (hloc auxEnv)) ?_ ?_ ?_
    · intro ι u L s hs W z hz
      rw [ShadowChain.pullback_read] at hz ⊢
      have hloc_in : (B.prod auxEnv).Local (A.prod auxEnv) (fun w => (f w.1, w.2)) :=
        fun _ _ _ h => ⟨hf h.1, h.2⟩
      have hlocL : (B.prod auxEnvL).Local (A.prod auxEnvL) (fun w => (f w.1, w.2)) :=
        fun _ _ _ h => ⟨hf h.1, h.2⟩
      obtain ⟨hz_as, hz_ch⟩ := (World.sees_comap (.of_forall fun _ => hloc_in)).mp hz
      have hL := hseesL L hs W _ hz_ch
      refine (World.sees_comap (.of_forall fun _ => hlocL)).mpr ⟨?_, hL⟩
      exact World.assigns_prod.mpr ⟨(World.assigns_prod.mp hz_as).1,
        (World.assigns_prod.mp hL.assigns).2⟩
    · intro ι u L s hs W z hz
      rw [ShadowChain.pullback_read] at hz ⊢
      have hloc_in : (B.prod auxEnv).Local (A.prod auxEnv) (fun w => (f w.1, w.2)) :=
        fun _ _ _ h => ⟨hf h.1, h.2⟩
      have hlocR : (B.prod auxEnvR).Local (A.prod auxEnvR) (fun w => (f w.1, w.2)) :=
        fun _ _ _ h => ⟨hf h.1, h.2⟩
      obtain ⟨hz_as, hz_ch⟩ := (World.sees_comap (.of_forall fun _ => hloc_in)).mp hz
      have hR := hseesR L hs W _ hz_ch
      refine (World.sees_comap (.of_forall fun _ => hlocR)).mpr ⟨?_, hR⟩
      exact World.assigns_prod.mpr ⟨(World.assigns_prod.mp hz_as).1,
        (World.assigns_prod.mp hR.assigns).2⟩
    · intro ι u L s hs W z hz k
      rw [ShadowChain.pullback_read] at hz
      have hloc_in : (B.prod auxEnv).Local (A.prod auxEnv) (fun w => (f w.1, w.2)) :=
        fun _ _ _ h => ⟨hf h.1, h.2⟩
      exact htap L hs W _ ((World.sees_comap (.of_forall fun _ => hloc_in)).mp hz).2 k

/-- Lift a `Run` from a single packet `A j` to `Env.pi A` by pullback along coordinate `j`. -/
def runPullPi {K J : Type} [Field K] [NumberField K] [Fintype J] {X : J → Type}
    [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] {A : ∀ j, Env (X j)}
    {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {x : ∀ j, LeafPath t → X j → BatchRing K q δ} (j : J)
    (r : Run (A j) δ ta H (x j)) :
    Run (Env.pi A) δ ta H (fun l w => x j l (w j)) where
  U := r.U
  finite := r.finite
  nonempty := r.nonempty
  E := r.E
  C := r.C.pullback (B := Env.pi A) (show (Env.pi A).Local (A j) (fun w => w j) from fun _ _ _ h => h j)
  y := fun w => r.y (w.1 j, w.2)
  realizes := isTreeShadow_pullback
    (show (Env.pi A).Local (A j) (fun w => w j) from fun _ _ _ h => h j) r.realizes

/-- Build a joint `Family` on `Env.pi A` directly from independent per-packet `Run`s, with
exact `Env.IsIso` to the product of packet+shadow environments so `Read.cost_pi` applies. -/
theorem family_of_runs {K Z : Type} [Field K] [NumberField K] [Fintype Z]
    {X : Z → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] {A : ∀ j, Env (X j)}
    {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {x : ∀ j, LeafPath t → X j → BatchRing K q δ}
    (run : ∀ j, Run (A j) δ ta H (x j)) :
    ∃ (r : Family (Env.pi A) δ ta H (fun j l w => x j l (w j)))
      (e : r.U ≃ ∀ j, (run j).U),
      r.C.err = ∑ j, (run j).C.err ∧
      r.E.IsIso (Env.pi fun j => (run j).E) e ∧
      (∀ w j k, r.out w (j, k) = ((run j).y (w.1 j, e w.2 j)).coeff k) ∧
      ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
        r.C.read L s = Finset.univ.sup fun j : Z =>
          ((run j).C.read L s).comap (B := fun _ => (Env.pi A).prod r.E)
            (fun _ z => (z.1 j, e z.2 j)) := by
  obtain ⟨U, hU, nU, E, D, e, _, herr, hiso, hread⟩ :=
    shadowChain_exists_pi (fun j => (run j).C)
  let r : Family (Env.pi A) δ ta H (fun j l w => x j l (w j)) :=
    { packet := fun j => runPullPi j (run j)
      U := U
      finite := hU
      nonempty := nU
      E := E
      C := D
      proj := fun j u => e u j
      projects := fun j => by
        refine ⟨fun I u₁ u₂ h => (hiso I u₁ u₂).mp h j, ?_⟩
        intro ι u L s W z hz
        rw [hread L s, World.sees_finset_sup] at hz
        have hj := hz.2 j (Finset.mem_univ j)
        have hloc_j : ((Env.pi A).prod E).Local ((A j).prod (run j).E)
            (fun w => (w.1 j, e w.2 j)) :=
          fun I a b h => ⟨h.1 j, (hiso I a.2 b.2).mp h.2 j⟩
        have hj' := ((World.sees_comap (.of_forall fun _ => hloc_j)).mp hj).2
        have hloc_pj : ((Env.pi A).prod (run j).E).Local ((A j).prod (run j).E)
            (fun w => (w.1 j, w.2)) :=
          fun _ _ _ h => ⟨h.1 j, h.2⟩
        have hloc_eval : (Env.pi A).Local (A j) (fun w => w j) := fun _ _ _ h => h j
        have hread_pb :
            (runPullPi j (run j)).C.read L s =
              ((run j).C.read L s).comap (B := fun _ => (Env.pi A).prod (run j).E)
                (fun _ w => (w.1 j, w.2)) :=
          ShadowChain.pullback_read L s hloc_eval (run j).C
        rw [hread_pb]
        refine (World.sees_comap (.of_forall fun _ => hloc_pj)).mpr ⟨?_, hj'⟩
        have hloc_u : ((Env.pi A).prod E).Local ((Env.pi A).prod (run j).E)
            (fun w => (w.1, e w.2 j)) :=
          fun I a b h => ⟨h.1, (hiso I a.2 b.2).mp h.2 j⟩
        exact hz.1.map (.of_forall fun _ => hloc_u) }
  exact ⟨r, e, herr, hiso, fun _ _ _ => rfl, hread⟩

end ProductShadow

/-! ## Section 2 · Subprograms, explicit-shadow comparison, and exact tap-vs-budget upper bound -/

section SubprogramsAndUpperBound

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u v τ ξ W G ε}

set_option maxHeartbeats 1500000 in
/-- Version of `CorrectedRoute.sequence` that accepts BOTH endpoint shadows `ra` and `rb`
explicitly (when `rs ≠ []`) with `ra.C.err, rb.C.err ≤ exp (-G) * m / 2`. -/
theorem sequence_between [Fintype Y] [IsGalois ℚ K] {Z : Type} [Fintype Z]
    {I : Sector} {tree : GateTree} {η : ℝ} {n q : ℕ} [NeZero q]
    {ta : TreeAngle tree η I} {idx : Z → LeafPath tree → Fin n → Y}
    {T m : ℝ} {D₁ D₂ : Polynomial ℝ} {err : ℝ → ℝ}
    (rs : List (CorrectedRoute U Y)) (a : MarkerState K Y)
    (hne : rs ≠ [])
    (ho : rs.Pairwise (fun x y => y.level < x.level))
    (h : ∀ x ∈ rs, x.Bounds C T err)
    (hold : ∀ x ∈ rs, ∀ y z, x.Earlier C x.order.head? ((a.R y).old z).D)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (hmasks : ∀ x ∈ rs, ∃ action : F → LeafPath tree → Prop,
      ∀ f j b d, x.active f (idx j b d) ↔ action f b)
    (hs : AllSizes T m D₁ D₂ rs a)
    (d : 𝓞 K) (B : Z → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    {H : ℝ} (hH : 0 ≤ H) (hdepth : 3 ^ tree.height * H ≤ T) (hm : 0 < m)
    (hr : 0 ≤ err G)
    (ra : Original a.R d ta idx B H) (rb : Original (finishAt rs a).R d ta idx B H)
    (ha : ra.C.err ≤ exp (-G) * m / 2) (hb : rb.C.err ≤ exp (-G) * m / 2)
    (sys : System K) (N : Type) [Fintype N] (b : N → Output K (Z × Fin q))
    (hf : ∀ i p, p ∈ visits rs → (b i).Good p) (hht : ∀ i, (b i).h ≤ H) :
    normalized a.R d ta idx B ra sys T m b - costSteps rs * loss D₁ D₂ err G ≤
      normalized (finishAt rs a).R d ta idx B rb sys T m b := by
  induction rs generalizing a with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp ho
    obtain ⟨action, hmk⟩ := hmasks x List.mem_cons_self
    have hh := h x List.mem_cons_self
    rw [AllSizes] at hs
    cases xs with
    | nil =>
      change normalized a.R d ta idx B ra sys T m b -
          (↑(x.order.length + 1 + 0) : ℝ) * loss D₁ D₂ err G ≤
        normalized (x.endAt a).R d ta idx B rb sys T m b
      rw [Nat.add_zero]
      exact x.compare_level d B a hh (hold x List.mem_cons_self) hsectors action hmk hs.1
        hH hdepth hm hr ra rb ha hb sys b
        (fun i p hp => hf i p (mem_union_left _ hp)) hht
    | cons y ys =>
      have tags : ∀ j b d, ((x.endAt a).R (idx j b d)).I = ta.leafSec b :=
        fun j b d => (x.result_sector x.order a _).trans (hsectors j b d)
      have old : ∀ z ∈ y :: ys, ∀ w i, z.Earlier C z.order.head? (((x.endAt a).R w).old i).D :=
        fun z hz => x.propagate z a x.order hh (hl z hz) z.order.head?
          (hold z (List.mem_cons_of_mem _ hz))
      obtain ⟨mid, hmid⟩ := ready_of_tags d B (x.endAt a) (G := G) hH hm tags
      have first := x.compare_level d B a hh (hold x List.mem_cons_self) hsectors action hmk hs.1
        hH hdepth hm hr ra mid ha hmid sys b (fun i p hp => hf i p (mem_union_left _ hp)) hht
      have rest := ih (x.endAt a) (List.cons_ne_nil y ys) ht
        (fun z hz => h z (List.mem_cons_of_mem _ hz)) old tags
        (fun z hz => hmasks z (List.mem_cons_of_mem _ hz)) hs.2 mid rb hmid hb
        (fun i p hp => hf i p (mem_union_right _ hp))
      change normalized a.R d ta idx B ra sys T m b -
          (↑(x.order.length + 1 + costSteps (y :: ys)) : ℝ) * loss D₁ D₂ err G ≤
        normalized (finishAt (y :: ys) (x.endAt a)).R d ta idx B rb sys T m b
      rw [Nat.cast_add, add_mul, ← sub_sub]
      exact (sub_le_sub first le_rfl).trans rest

/-- Descending prefix of length `g₀` of `program U leaf shift candidate symbol`. -/
def subprogram {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1)) (g₀ : ℕ) :
    List (CorrectedRoute U Y) :=
  (program U leaf shift candidate symbol).take g₀

lemma subprogram_length {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1)) {g₀ : ℕ} (hg : g₀ ≤ L) :
    (subprogram U leaf shift candidate symbol g₀).length = g₀ := by
  rw [subprogram, List.length_take, program_length, Nat.min_eq_left hg]

lemma subprogram_descending {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1)) (g₀ : ℕ) :
    (subprogram U leaf shift candidate symbol g₀).Pairwise (fun a b => b.level < a.level) :=
  (program_descending U leaf shift candidate symbol).sublist (List.take_sublist g₀ _)

lemma subprogram_mem_program {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1)) (g₀ : ℕ)
    {r : CorrectedRoute U Y} (hr : r ∈ subprogram U leaf shift candidate symbol g₀) :
    r ∈ program U leaf shift candidate symbol :=
  List.mem_of_mem_take hr

/-- Raise a marker test from height `T - u` by `u ≥ 0` in any lab `L : ScaledModel v κ`. -/
theorem read_before_raise [Profiles] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (R : F → Row K X A) {T u : ℝ} (hu : 0 ≤ u) :
    ((before R (T - u)).read L).raise u =
      Read.tap (up u) (fun _ => id) ⊔ (before R T).read L := by
  unfold before Row.original stack
  simp only [Test.read_sum]
  rw [Read.raise_finset_sup _ _ hu, Read.raise_bot hu]
  have hrow (l : F) :
      ((Finset.univ.sup fun i => (Period.test (R l).typed ((R l).old i) (T - u)).read L)).raise u =
        Read.tap (up u) (fun _ => id) ⊔
          Finset.univ.sup fun i => (Period.test (R l).typed ((R l).old i) T).read L := by
    rw [Read.raise_finset_sup _ _ hu, Read.raise_bot hu]
    refine le_antisymm ?_ ?_
    · refine sup_le le_sup_left (Finset.sup_le fun i _ => ?_)
      simp only [Period.test, Test.read_win, Win.slope_one (by rfl : (Win.marker _ _ _).d = 1)]
      rw [Win.raise_read L _ hu, Read.raise_bot hu, sub_add_cancel]
      refine sup_le le_sup_left (le_sup_of_le_right ?_)
      exact Finset.le_sup (f := fun i => Win.read L
        (Win.marker (R l).I (((R l).old i).g ∘ (R l).z) ((R l).typed.post ((R l).old i).g))
        ((R l).old i).D T 0) (Finset.mem_univ i)
    · refine sup_le le_sup_left (Finset.sup_le fun i _ => ?_)
      have hi := Finset.le_sup (s := Finset.univ)
        (f := fun i => ((Period.test (R l).typed ((R l).old i) (T - u)).read L).raise u)
        (Finset.mem_univ i)
      refine le_trans ?_ (le_sup_of_le_right hi)
      simp only [Period.test, Test.read_win, Win.slope_one (by rfl : (Win.marker _ _ _).d = 1)]
      rw [Win.raise_read L _ hu, sub_add_cancel]
      exact le_sup_right
  simp_rw [hrow]
  refine le_antisymm ?_ ?_
  · refine sup_le le_sup_left (Finset.sup_le fun l _ => ?_)
    refine sup_le le_sup_left (le_sup_of_le_right ?_)
    exact Finset.le_sup (f := fun l => Finset.univ.sup fun i =>
      (Period.test (R l).typed ((R l).old i) T).read L) (Finset.mem_univ l)
  · refine sup_le le_sup_left (Finset.sup_le fun l _ => ?_)
    have hl := Finset.le_sup (s := Finset.univ)
      (f := fun l => Read.tap (up u) (fun _ => id) ⊔
        Finset.univ.sup fun i => (Period.test (R l).typed ((R l).old i) T).read L)
      (Finset.mem_univ l)
    exact le_sup_right.trans (hl.trans le_sup_right)

/-- Cost of `before R h` is bounded above by `budget R h` whenever `0 ≤ h`. -/
theorem cost_before_le_budget [Profiles] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) [L.WindowLaws]
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (R : F → Row K X A) {h : ℝ} (hh : 0 ≤ h) :
    ((before R h).read L).cost ≤ Asymptotic.const L.U (budget R h) := by
  have hub : ((before R h).read L).UB ⊥ (Asymptotic.const L.U (budget R h)) := by
    unfold before Row.original stack budget
    simp only [Test.read_sum, map_sum]
    have hbot : (⊥ : Read L.series (fun _ => A)) = Finset.univ.sup (fun _ : F => ⊥) := by simp
    rw [hbot]
    refine Read.ub_finset_sup fun l _ => ?_
    rw [Finset.mul_sum, map_sum]
    have hbot' : (⊥ : Read L.series (fun _ => A)) = Finset.univ.sup (fun _ : Fin (R l).n => ⊥) := by
      simp
    rw [hbot']
    refine Read.ub_finset_sup fun i _ => ?_
    simp only [Period.test, Test.read_win, Win.slope_one (by rfl : (Win.marker _ _ _).d = 1)]
    have hwin := Win.read_ub_bot L (Win.marker (R l).I (((R l).old i).g ∘ (R l).z)
      ((R l).typed.post _)) (D := ((R l).old i).D) hh le_rfl
    have heq : (Win.marker (R l).I (((R l).old i).g ∘ (R l).z)
          ((R l).typed.post _)).cut.J.mass * (((R l).old i).D.len * h + 0 * ((R l).old i).D.width) =
        (R l).I.mass * h * ((R l).old i).D.len := by
      change (R l).I.mass * (((R l).old i).D.len * h + 0 * ((R l).old i).D.width) = _
      ring
    rwa [heq] at hwin
  have hcost := hub.cost
  simpa only [Read.cost_bot, zero_add] using hcost

/-- Exact raising upper bound: for `0 ≤ u ≤ T`,
`(Read.tap (up u) id ⊔ (before R T).read L).cost - budget R T ≤ (Read.tap (up u) id).cost - budget R u`. -/
theorem cost_tap_sup_before_sub_budget [Profiles] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    [L.WindowLaws] {X : Type} [Finite X] [Nonempty X] {A : Env X} (R : F → Row K X A)
    {u T : ℝ} (hu : 0 ≤ u) (huT : u ≤ T) :
    (Read.tap (up u) (fun _ => id) ⊔ (before R T).read L).cost - Asymptotic.const L.U (budget R T) ≤
      (Read.tap (up u) (fun _ => id) : Read L.series (fun _ => A)).cost -
        Asymptotic.const L.U (budget R u) := by
  rw [← read_before_raise L R hu, Read.cost_raise _ hu]
  have h1 := cost_before_le_budget L R (sub_nonneg.mpr huT)
  have hbud : budget R (T - u) - budget R T = -budget R u := by
    unfold budget
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  have h2 : Asymptotic.const L.U (budget R (T - u)) - Asymptotic.const L.U (budget R T) =
      -Asymptotic.const L.U (budget R u) := by
    rw [← map_sub, hbud, map_neg]
  have h3 := add_le_add_right h1 (Read.tap (up u) (fun _ => id) : Read L.series (fun _ => A)).cost
  have h4 := sub_le_sub_right h3 (Asymptotic.const L.U (budget R T))
  calc ((before R (T - u)).read L).cost +
          (Read.tap (up u) (fun _ => id) : Read L.series (fun _ => A)).cost -
          Asymptotic.const L.U (budget R T)
      = (Read.tap (up u) (fun _ => id) : Read L.series (fun _ => A)).cost +
          ((before R (T - u)).read L).cost - Asymptotic.const L.U (budget R T) := by abel
    _ ≤ (Read.tap (up u) (fun _ => id) : Read L.series (fun _ => A)).cost +
          Asymptotic.const L.U (budget R (T - u)) - Asymptotic.const L.U (budget R T) := h4
    _ = (Read.tap (up u) (fun _ => id) : Read L.series (fun _ => A)).cost +
          (Asymptotic.const L.U (budget R (T - u)) - Asymptotic.const L.U (budget R T)) := by abel
    _ = (Read.tap (up u) (fun _ => id) : Read L.series (fun _ => A)).cost -
          Asymptotic.const L.U (budget R u) := by rw [h2, sub_eq_add_neg]

/-- One `MarkerState.next` step decreases `(tap (up u) id).cost - budget u` whenever every row's
added bands have total length at least `log |Digit|`. -/
theorem tap_id_sub_budget_next {ι : Type} {u_f : Ultrafilter ι} (L : Series u_f)
    [Fintype Y] (a : MarkerState K Y)
    (S : Y → Row K (a.X × Digits a.R) (a.A.prod (tags a.R)))
    {u : ℝ} (hu : 0 ≤ u)
    (hcov : ∀ y, log (Nat.card (a.R y).Digit : ℝ) ≤ ∑ j, ∑ z ∈ (a.R y).s j, ((a.R y).D j z).len) :
    (Read.tap (up u) (fun _ => id) : Read L (fun _ => (a.next S).A)).cost -
        Asymptotic.const u_f (budget (a.next S).R u) ≤
      (Read.tap (up u) (fun _ => id) : Read L (fun _ => a.A)).cost -
        Asymptotic.const u_f (budget a.R u) := by
  have htap_prod :
      (Read.tap (up u) (fun _ => id) : Read L (fun _ => a.A.prod (tags a.R))).cost =
        (Read.tap (up u) (fun _ => id) : Read L (fun _ => a.A)).cost +
          (Read.tap (up u) (fun _ => id) : Read L (fun _ => tags a.R)).cost := by
    have hsplit : (Read.tap (up u) (fun _ => id) : Read L (fun _ => a.A.prod (tags a.R))) =
        (Read.tap (up u) (fun _ => id) : Read L (fun _ => a.A)).left (fun _ => tags a.R) ⊔
          (Read.tap (up u) (fun _ => id) : Read L (fun _ => tags a.R)).right (fun _ => a.A) := by
      refine Read.ext fun W x ha => ?_
      rw [World.sees_tap, World.sees_sup,
        World.sees_comap (.of_forall fun _ => Env.local_fst),
        World.sees_comap (.of_forall fun _ => Env.local_snd),
        World.sees_tap, World.sees_tap]
      refine ⟨fun ⟨_, h⟩ => ⟨⟨ha, ha.map (.of_forall fun _ => Env.local_fst), h.map (fun _ => Prod.fst)⟩,
        ⟨ha, ha.map (.of_forall fun _ => Env.local_snd), h.map (fun _ => Prod.snd)⟩⟩,
        fun ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩ => ⟨ha, h1.pair h2⟩⟩
    rw [hsplit, Read.cost_prod]
  have htags :
      (Read.tap (up u) (fun _ => id) : Read L (fun _ => tags a.R)).cost =
        Asymptotic.const u_f (capacity a.R u) := by
    rw [tags, Read.cost_tap_id_pi (A := fun y _ => Env.atom (a.R y).I (a.R y).Digit),
      capacity, map_sum]
    exact Finset.sum_congr rfl fun y _ => Read.cost_tap_id_atom_up hu
  have hcap_le : capacity a.R u ≤ debit a.R u (addedLen a.R) := by
    unfold capacity debit addedLen
    refine Finset.sum_le_sum fun y _ => ?_
    exact mul_le_mul_of_nonneg_left (hcov y) (mul_nonneg (a.R y).I.mass_pos.le hu)
  change (Read.tap (up u) (fun _ => id) : Read L (fun _ => a.A.prod (tags a.R))).cost -
      Asymptotic.const u_f (budget (updated a.R S) u) ≤ _
  rw [htap_prod, htags, budget_updated, map_add]
  have hcap_a := Asymptotic.const_le (u := u_f).mpr hcap_le
  have hlin : (Read.tap (up u) (fun _ => id) : Read L (fun _ => a.A)).cost +
        Asymptotic.const u_f (capacity a.R u) -
        (Asymptotic.const u_f (budget a.R u) + Asymptotic.const u_f (debit a.R u (addedLen a.R))) =
      ((Read.tap (up u) (fun _ => id) : Read L (fun _ => a.A)).cost -
        Asymptotic.const u_f (budget a.R u)) +
        (Asymptotic.const u_f (capacity a.R u) - Asymptotic.const u_f (debit a.R u (addedLen a.R))) := by
    abel
  rw [hlin]
  exact add_le_of_nonpos_right (sub_nonpos.mpr hcap_a)

/-- Every `CorrectedRoute` step (singleton or completion) satisfies `log |Digit| ≤ ∑ addedLen`. -/
lemma correctedRoute_cov [IsGalois ℚ K] (r : CorrectedRoute U Y) (a : MarkerState K Y)
    (o : Option (RunKey F k e)) (hε : 0 ≤ ε) (y : Y) :
    log (Nat.card ((r.prepare o a).R y).Digit : ℝ) ≤
      ∑ j, ∑ z ∈ ((r.prepare o a).R y).s j, (((r.prepare o a).R y).D j z).len := by
  cases o with
  | some i =>
    let w := CorrectedRoute.place (U := U) i
    change log (Nat.card (correctedRow (a.R y) w (g i.1.1) ((U.data i.1).c i.2)
      (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)).Digit : ℝ) ≤ _
    by_cases hact : r.active i.1.1 y
    · have hcard : Nat.card (correctedRow (a.R y) w (g i.1.1) ((U.data i.1).c i.2)
          (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)).Digit =
          w.resPrime.val := by
        change Nat.card (𝓞 K ⧸ (if r.active i.1.1 y then w.asIdeal.comap (g i.1.1) else ⊤)) = _
        rw [ite_eq_left hact]
        exact card_comap ((U.q i.1).toRawSplit.place_f σ i.2) (g i.1.1).toRingHom
      rw [hcard]
      have hlen_rhs :
          (∑ j : Fin (correctedRow (a.R y) w (g i.1.1) ((U.data i.1).c i.2)
              (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)).k,
            ∑ z ∈ (correctedRow (a.R y) w (g i.1.1) ((U.data i.1).c i.2)
              (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)).s j,
            ((correctedRow (a.R y) w (g i.1.1) ((U.data i.1).c i.2)
              (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)).D j z).len) =
          (r.single i).len := by
        have hk : (correctedRow (a.R y) w (g i.1.1) ((U.data i.1).c i.2)
            (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)).k = 1 :=
          ite_eq_left hact
        let j0 : Fin (correctedRow (a.R y) w (g i.1.1) ((U.data i.1).c i.2)
            (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)).k := ⟨0, by omega⟩
        rw [Finset.sum_eq_single j0]
        · change ∑ z ∈ ({0} : Finset ℕ), (r.single i).len = (r.single i).len
          simp
        · intro b _ hb
          exfalso
          exact hb (Fin.ext (by omega))
        · intro h; exact False.elim (h (Finset.mem_univ _))
      change log (w.resPrime.val : ℝ) ≤
        ∑ j : Fin (correctedRow (a.R y) w (g i.1.1) ((U.data i.1).c i.2)
            (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)).k,
          ∑ z ∈ (correctedRow (a.R y) w (g i.1.1) ((U.data i.1).c i.2)
            (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)).s j,
          ((correctedRow (a.R y) w (g i.1.1) ((U.data i.1).c i.2)
            (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)).D j z).len
      rw [hlen_rhs]
      have hpos : 0 < runWidth (U.Z.P i.1.1).free e i.1.2.val :=
        (U.Z.placed.span_bounds (label U.Z.P i)).1
      have hslen : (r.single i).len = runWidth (U.Z.P i.1.1).free e i.1.2.val + 2 * ε := by
        unfold CorrectedRoute.single singletonBand span
        exact logBand_len _ hpos hε
      rw [hslen]
      have hw : w.resPrime.val = (U.q i.1).v.resPrime.val :=
        (U.q i.1).toRawSplit.place_prime σ i.2
      rw [hw]
      exact (U.window i.1).2
    · have hsub : Subsingleton (correctedRow (a.R y) w (g i.1.1) ((U.data i.1).c i.2)
          (r.single i) (r.active i.1.1 y) (r.factor y) (r.factor_run i y)).Digit := by
        change Subsingleton (𝓞 K ⧸ (if r.active i.1.1 y then w.asIdeal.comap (g i.1.1) else ⊤))
        rw [ite_eq_right hact]
        exact Ideal.Quotient.subsingleton_iff.mpr rfl
      rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩, Nat.cast_one, log_one]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun z _ => (Band.len_pos _).le
  | none =>
    let hv := r.finalPrime
    have hcard : log (Nat.card ((r.prepare none a).R y).Digit : ℝ) =
        (e : ℝ) * log (hv.v.resPrime.val : ℝ) := by
      have hP : ((r.prepare none a).R y).P =
          ⨅ j : Fin e, hv.v.asIdeal.comap ((runAut (σ j)).toRingHom) :=
        (completion_ideal hv.v hv.he hv.hf σ).symm
      have hind : Pairwise (Function.onFun IsCoprime fun j : Fin e =>
          hv.v.asIdeal.comap ((runAut (σ j)).toRingHom)) :=
        completion_independent hv.v hv.he hv.hf σ
      change log (Nat.card (𝓞 K ⧸ ((r.prepare none a).R y).P) : ℝ) = _
      rw [hP, Nat.card_congr (Ideal.quotientInfRingEquivPiQuotient _ hind).toEquiv, Nat.card_pi]
      simp only [card_comap hv.hf, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow, Real.log_pow]
    rw [hcard]
    have he : 0 < e := U.Z.placed.degree
    have hs : r.symbol.val ≤ k := Nat.le_of_lt_succ r.symbol.isLt
    calc (e : ℝ) * log (hv.v.resPrime.val : ℝ)
        = ∑ _j : Fin e, log (hv.v.resPrime.val : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin e, ∑ z ∈ ((r.prepare none a).R y).s j, (((r.prepare none a).R y).D j z).len := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsum := TilingPlan.completion_sum (U.Z.P (r.source y j)) he hs
            (U.Z.t (r.level, .inl r.candidate))
            (Schedule.start U.Z.P U.Z.t r.level (r.source y j))
            (r.shift y) hε
          change log (hv.v.resPrime.val : ℝ) ≤
            ∑ z ∈ Finset.range ((U.Z.P (r.source y j)).completion r.symbol.val
              (U.Z.t (r.level, .inl r.candidate))
              (Schedule.start U.Z.P U.Z.t r.level (r.source y j))
              (r.shift y) ε).n,
              (((U.Z.P (r.source y j)).completion r.symbol.val
                (U.Z.t (r.level, .inl r.candidate))
                (Schedule.start U.Z.P U.Z.t r.level (r.source y j))
                (r.shift y) ε).D z).len
          rw [hsum, periods_at Fresh.weight U.Z.p r.symbol]
          have hnn : 0 ≤ (((U.Z.P (r.source y j)).tiles e r.symbol.val).card : ℝ) * (2 * ε) := by
            positivity
          have hweq : (U.Z.p (some r.symbol)).weight = log (hv.v.resPrime.val : ℝ) := rfl
          linarith only [hnn, hweq]

/-- Telescoping tap-minus-budget bound across an entire `finishAt rs a` program. -/
theorem tap_id_sub_budget_finishAt [IsGalois ℚ K] [Fintype Y]
    {ι : Type} {u_f : Ultrafilter ι} (L : Series u_f)
    (rs : List (CorrectedRoute U Y)) (a : MarkerState K Y)
    (hε : 0 ≤ ε) {u : ℝ} (hu : 0 ≤ u) :
    (Read.tap (up u) (fun _ => id) : Read L (fun _ => (finishAt rs a).A)).cost -
        Asymptotic.const u_f (budget (finishAt rs a).R u) ≤
      (Read.tap (up u) (fun _ => id) : Read L (fun _ => a.A)).cost -
        Asymptotic.const u_f (budget a.R u) := by
  have hresult (r : CorrectedRoute U Y) (xs : List (RunKey F k e)) (cur : MarkerState K Y) :
      (Read.tap (up u) (fun _ => id) : Read L (fun _ => (r.result xs cur).A)).cost -
          Asymptotic.const u_f (budget (r.result xs cur).R u) ≤
        (Read.tap (up u) (fun _ => id) : Read L (fun _ => cur.A)).cost -
          Asymptotic.const u_f (budget cur.R u) := by
    induction xs generalizing cur with
    | nil =>
      exact tap_id_sub_budget_next L (r.prepare none cur) _ hu
        (fun y => correctedRoute_cov r cur none hε y)
    | cons i xs ih =>
      exact (ih (r.After cur i)).trans
        (tap_id_sub_budget_next L (r.prepare (some i) cur) _ hu
          (fun y => correctedRoute_cov r cur (some i) hε y))
  induction rs generalizing a with
  | nil => exact le_rfl
  | cons r rs ih =>
    have hdiv :
        (Read.tap (up u) (fun _ => id) : Read L (fun _ => (r.endAt a).A)).cost -
            Asymptotic.const u_f (budget (r.endAt a).R u) =
          (Read.tap (up u) (fun _ => id) : Read L (fun _ => (r.result r.order a).A)).cost -
            Asymptotic.const u_f (budget (r.result r.order a).R u) := rfl
    exact (ih (r.endAt a)).trans (hdiv.le.trans (hresult r r.order a))

/-- Exact full-input tap cost of `rawBatch a ta r` at height `u ≥ 0`. -/
theorem tap_id_rawBatch_cost {ι : Type} {u_f : Ultrafilter ι} (L : Series u_f)
    {tree : GateTree} {D : ℕ} {η : ℝ} {I : Sector}
    {Z : Type} [Fintype Z] [Nonempty Z]
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (r : Z → ℕ)
    {u : ℝ} (hu : 0 ≤ u) :
    (Read.tap (up u) (fun _ => id) : Read L (fun _ => (rawBatch a ta r).A)).cost =
      Asymptotic.const u_f (∑ j : Z, (a.q : ℝ) * I.mass * u * (eK K : ℝ) * a.width (r j)) := by
  change (Read.tap (up u) (fun _ => id) : Read L (fun _ => Env.pi fun j => rawLeafEnv a ta (r j))).cost = _
  rw [Read.cost_tap_id_pi (A := fun j _ => rawLeafEnv a ta (r j)), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold rawLeafEnv
  rw [Read.cost_tap_id_pi (A := fun p _ => Env.atom (ta.leafSec p) (a.leaf (r j) p).α)]
  have hleaf (p : LeafPath tree) :
      (Read.tap (up u) (fun _ => id) :
        Read L (fun _ => Env.atom (ta.leafSec p) (a.leaf (r j) p).α)).cost =
        Asymptotic.const u_f (I.mass * u * ((a.q : ℝ) * (eK K : ℝ) * p.share * a.width (r j))) := by
    rw [Read.cost_tap_id_atom_up hu, ta.leafSec_mass, ← ta.sec_mass, Nat.card_eq_fintype_card,
      a.log_card_leaf (r j) p]
  simp_rw [hleaf, ← map_sum]
  congr 1
  have hsum : ∑ p : LeafPath tree, I.mass * u * ((a.q : ℝ) * (eK K : ℝ) * p.share * a.width (r j)) =
      ((a.q : ℝ) * I.mass * u * (eK K : ℝ) * a.width (r j)) * ∑ p : LeafPath tree, p.share := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsum, LeafPath.sum_share, mul_one]

/-- Budget of `rawBatch a ta r` is identically `0`. -/
lemma budget_rawBatch {tree : GateTree} {D : ℕ} {η : ℝ} {I : Sector}
    {Z : Type} [Fintype Z] [Nonempty Z]
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (r : Z → ℕ) (h : ℝ) :
    budget (rawBatch a ta r).R h = 0 := by
  unfold budget
  refine Finset.sum_eq_zero fun l _ => ?_
  change (ta.leafSec l.2.1).mass * h * ∑ i : Fin 0, _ = 0
  simp

/-- Marker test `before` on `rawBatch a ta r` is identically `0`. -/
lemma before_rawBatch {tree : GateTree} {D : ℕ} {η : ℝ} {I : Sector}
    {Z : Type} [Fintype Z] [Nonempty Z]
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (r : Z → ℕ) (h : ℝ) :
    before (rawBatch a ta r).R h = 0 := by
  unfold before Row.original stack
  refine Finset.sum_eq_zero fun l _ => ?_
  change ∑ i : Fin 0, _ = 0
  simp

/-- General finite-quotient supply lemma extracted from `prop_C1_raw_upper`:
on ANY `IsTreeShadow A δ ta H leaf ch out`, raising the full base tap `Read.tap (up u) id`
together with `ch.read L 1` supplies `out` literally at height `u` whenever `0 ≤ u ≤ H`. -/
theorem isTreeShadow_lit_le_tap_id {ι : Type} {u_f : Ultrafilter ι} (L : Series u_f)
    {X Aux : Type} [Finite X] [Nonempty X] [Finite Aux] [Nonempty Aux]
    {A : Env X} {auxEnv : Env Aux} {t : GateTree} {η : ℝ} {sec : Sector}
    {q : ℕ} [NeZero q] {δ : 𝓞 K} {ta : TreeAngle t η sec} {H : ℝ}
    {leaf : LeafPath t → X → BatchRing K q δ}
    (hleaf : ∀ p, A.Typed (ta.leafSec p) (leaf p))
    {ch : ShadowChain A Aux auxEnv} {out : X × Aux → BatchRing K q δ}
    (hts : IsTreeShadow A δ ta H leaf ch out)
    {u : ℝ} (hu : 0 ≤ u) (huH : u ≤ H) :
    (Read.tap (up u) (fun _ z => out z) : Read L (fun _ => A.prod auxEnv)) ⊔ ch.read L 1 ≤
      (Read.tap (up u) (fun _ => id) : Read L (fun _ => A)).left (fun _ => auxEnv) ⊔
        ch.read L 1 := by
  let : Fintype (X × Aux) := Fintype.ofFinite _
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  let S := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let : Fintype S := Fintype.ofFinite S
  let N_big : ℕ := 1 +
    ∑ z₁ : X × Aux, ∑ z₂ : X × Aux, ∑ k : Fin q, ∑ r : S,
      (b.equivFun ((out z₁ - out z₂).coeff k) r).natAbs
  have hN_pos : 0 < N_big := Nat.add_pos_left one_pos _
  have : NeZero N_big := ⟨hN_pos.ne'⟩
  let I_big : Ideal (BatchRing K q δ) := Ideal.span {((N_big : ℕ) : BatchRing K q δ)}
  let R_big := BatchRing K q δ ⧸ I_big
  have hfin_big : Finite R_big := by
    let toBig : (Fin q → S → ZMod N_big) → R_big := fun c =>
      Ideal.Quotient.mk I_big ⟨fun k => ∑ r : S, ((c k r).val : ℤ) • b r⟩
    have hsurj : Function.Surjective toBig := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨fun k r => (b.equivFun (x.coeff k) r : ZMod N_big), ?_⟩
      apply Ideal.Quotient.eq.mpr
      let q_elem : BatchRing K q δ :=
        ⟨fun k => ∑ r : S, ((((b.equivFun (x.coeff k) r : ZMod N_big).val : ℤ) -
          b.equivFun (x.coeff k) r) / (N_big : ℤ)) • b r⟩
      have hdiv_all (k : Fin q) (r : S) :
          (N_big : ℤ) ∣ (((b.equivFun (x.coeff k) r : ZMod N_big).val : ℤ) -
            b.equivFun (x.coeff k) r) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      have hdiff_eq :
          (⟨fun k => ∑ r : S, (((b.equivFun (x.coeff k) r : ZMod N_big).val : ℤ)) • b r⟩ - x :
            BatchRing K q δ) = ((N_big : ℕ) : BatchRing K q δ) * q_elem := by
        apply BatchRing.ext
        funext k
        have hnat_mul : (((N_big : ℕ) : BatchRing K q δ) * q_elem).coeff k =
            (N_big : ℤ) • q_elem.coeff k := by
          have : ((N_big : ℕ) : BatchRing K q δ) * q_elem = N_big • q_elem := by rw [nsmul_eq_mul]
          rw [this]
          let ev : BatchRing K q δ →+ 𝓞 K :=
            { toFun := fun z => z.coeff k, map_zero' := rfl, map_add' := fun _ _ => rfl }
          change ev (N_big • q_elem) = (N_big : ℤ) • ev q_elem
          rw [map_nsmul ev N_big q_elem, natCast_zsmul]
        rw [hnat_mul, BatchRing.sub_coeff]
        have hx_exp : x.coeff k = ∑ r : S, (b.equivFun (x.coeff k) r) • b r :=
          (b.sum_equivFun (x.coeff k)).symm
        conv_lhs => rw [hx_exp]
        rw [← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← sub_smul, smul_smul, Int.mul_ediv_cancel' (hdiv_all k r)]
      rw [hdiff_eq]
      exact Ideal.mul_mem_right q_elem I_big (Ideal.subset_span rfl)
    exact Finite.of_surjective toBig hsurj
  have hinj_out : ∀ z₁ z₂, Ideal.Quotient.mk I_big (out z₁) = Ideal.Quotient.mk I_big (out z₂) →
      out z₁ = out z₂ := by
    intro z₁ z₂ heq
    have hmem : out z₁ - out z₂ ∈ I_big := Ideal.Quotient.eq.mp heq
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨y, hy⟩ := hmem
    apply sub_eq_zero.mp
    apply BatchRing.ext
    funext k
    apply b.equivFun.injective
    funext r
    simp only [BatchRing.zero_coeff, map_zero, Pi.zero_apply]
    have hcoeff : (out z₁ - out z₂).coeff k = (N_big : ℤ) • y.coeff k := by
      have : ((N_big : ℕ) : BatchRing K q δ) * y = N_big • y := by rw [nsmul_eq_mul]
      rw [hy, this]
      let ev : BatchRing K q δ →+ 𝓞 K :=
        { toFun := fun z => z.coeff k, map_zero' := rfl, map_add' := fun _ _ => rfl }
      change ev (N_big • y) = (N_big : ℤ) • ev y
      rw [map_nsmul ev N_big y, natCast_zsmul]
    have hdvd : (N_big : ℤ) ∣ b.equivFun ((out z₁ - out z₂).coeff k) r := by
      rw [hcoeff, map_zsmul, Pi.smul_apply, smul_eq_mul]; exact dvd_mul_right _ _
    have hlt : (b.equivFun ((out z₁ - out z₂).coeff k) r).natAbs < N_big := by
      have h1 : (b.equivFun ((out z₁ - out z₂).coeff k) r).natAbs ≤
          ∑ r' : S, (b.equivFun ((out z₁ - out z₂).coeff k) r').natAbs :=
        Finset.single_le_sum (f := fun r' : S => (b.equivFun ((out z₁ - out z₂).coeff k) r').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have h2 : (∑ r' : S, (b.equivFun ((out z₁ - out z₂).coeff k) r').natAbs) ≤
          ∑ k' : Fin q, ∑ r' : S, (b.equivFun ((out z₁ - out z₂).coeff k') r').natAbs :=
        Finset.single_le_sum
          (f := fun k' : Fin q => ∑ r' : S, (b.equivFun ((out z₁ - out z₂).coeff k') r').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have h3 : (∑ k' : Fin q, ∑ r' : S, (b.equivFun ((out z₁ - out z₂).coeff k') r').natAbs) ≤
          ∑ z₂' : X × Aux, ∑ k' : Fin q, ∑ r' : S,
            (b.equivFun ((out z₁ - out z₂').coeff k') r').natAbs :=
        Finset.single_le_sum
          (f := fun z₂' : X × Aux => ∑ k' : Fin q, ∑ r' : S,
            (b.equivFun ((out z₁ - out z₂').coeff k') r').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ z₂)
      have h4 : (∑ z₂' : X × Aux, ∑ k' : Fin q, ∑ r' : S,
            (b.equivFun ((out z₁ - out z₂').coeff k') r').natAbs) ≤
          ∑ z₁' : X × Aux, ∑ z₂' : X × Aux, ∑ k' : Fin q, ∑ r' : S,
            (b.equivFun ((out z₁' - out z₂').coeff k') r').natAbs :=
        Finset.single_le_sum
          (f := fun z₁' : X × Aux => ∑ z₂' : X × Aux, ∑ k' : Fin q, ∑ r' : S,
            (b.equivFun ((out z₁' - out z₂').coeff k') r').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ z₁)
      dsimp only [N_big]; omega
    have hnat_dvd : N_big ∣ (b.equivFun ((out z₁ - out z₂).coeff k) r).natAbs := by
      simpa using Int.natCast_dvd.mp hdvd
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hnat_dvd hlt)
  let invBig : R_big → BatchRing K q δ := fun r =>
    if h : ∃ z, Ideal.Quotient.mk I_big (out z) = r then out h.choose else 0
  have hinvBig (z) : invBig (Ideal.Quotient.mk I_big (out z)) = out z := by
    dsimp only [invBig]
    rw [dite_eq_left ⟨z, rfl⟩]
    exact hinj_out _ z (Exists.choose_spec (⟨z, rfl⟩ : ∃ z', Ideal.Quotient.mk I_big (out z') = _))
  refine sup_le ?_ le_sup_right
  refine Read.le_iff.mpr fun W z hz => ?_
  have hha := hz.assigns
  have hT := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp (World.sees_sup.mp hz).1).2
  have hch := (World.sees_sup.mp hz).2
  have hAtX := (World.sees_tap.mp hT).2
  have hev := hts.treeEval (Ideal.Quotient.mk I_big) L zero_le_one W z hch
  have hw0 : TreeEval.weightedAvg η (fun _ : LeafPath t => (0 : ℝ)) = 0 := by
    unfold TreeEval.weightedAvg; simp
  have hprop := hev.propagate_shifted (C := u) hu (fun _ : LeafPath t => (le_rfl : (0 : ℝ) ≤ 0))
    (fun p => World.has_tap.mpr
      ⟨(hha.map (.of_forall fun _ => Env.local_fst)).typed
          (f := fun _ x => Ideal.Quotient.mk I_big (leaf p x))
          (.of_forall fun _ _ _ hx => by dsimp only; rw [hleaf p hx]),
        by rw [add_zero]; exact hAtX.map (fun _ x => Ideal.Quotient.mk I_big (leaf p x))⟩)
    (by rw [hw0, add_zero, one_mul]; exact huH)
  rw [hw0, add_zero] at hprop
  have hAt_big : W.At (up u) (fun i w => Ideal.Quotient.mk I_big (out (z i w))) :=
    (World.has_tap.mp hprop).2
  exact World.sees_tap.mpr ⟨hha,
    (hAt_big.map (fun _ r => invBig r)).congr (.of_forall fun _ => funext fun _ => hinvBig _)⟩

end SubprogramsAndUpperBound

/-! ## Section 3 · `rootQuotToModO`, output families, and `lem:C4-full` -/

section FullCalibration

variable {K : Type} [Field K] [NumberField K]

/-- Every place in `A.Place = Option A.L.ι` is distinct. -/
lemma treeAlphabet_finPlace_injective {t : GateTree} {D : ℕ} (A : TreeAlphabet K t D) :
    Function.Injective A.finPlace := by
  intro w₁ w₂ h
  cases w₁ with
  | none =>
    cases w₂ with
    | none => rfl
    | some i =>
      exfalso
      dsimp only [TreeAlphabet.finPlace] at h
      have hmem : (D : 𝓞 K) ∈ (A.L.v i).asIdeal :=
        Ideal.pow_le_self (A.L.pos i).ne' (A.L.mem i)
      rw [← h] at hmem
      exact A.hv₀ hmem
  | some i =>
    cases w₂ with
    | none =>
      exfalso
      dsimp only [TreeAlphabet.finPlace] at h
      have hmem : (D : 𝓞 K) ∈ (A.L.v i).asIdeal :=
        Ideal.pow_le_self (A.L.pos i).ne' (A.L.mem i)
      rw [h] at hmem
      exact A.hv₀ hmem
    | some j =>
      exact congrArg some (A.L.inj h)

/-- The canonical ring homomorphism `rootQuotHom A n : BatchRing K A.q A.δ →+* A.RootQuot n`
is surjective (Chinese Remainder Theorem across the distinct finite places `A.finPlace`). -/
theorem rootQuotHom_surjective {t : GateTree} {D : ℕ} (A : TreeAlphabet K t D) (n : ℕ) :
    Function.Surjective (rootQuotHom A n) := by
  intro y
  choose rep hrep using fun w : A.Place => Ideal.Quotient.mk_surjective (y w)
  have hprime (w : A.Place) : Prime (A.finPlace w).asIdeal := (A.finPlace w).prime
  have hne : Pairwise fun w₁ w₂ : A.Place => (A.finPlace w₁).asIdeal ≠ (A.finPlace w₂).asIdeal :=
    fun w₁ w₂ h => fun he => h (treeAlphabet_finPlace_injective A (IsDedekindDomain.HeightOneSpectrum.ext he))
  choose z hz using fun k : Fin A.q =>
    IsDedekindDomain.exists_forall_sub_mem_ideal (s := Finset.univ)
      (fun w : A.Place => (A.finPlace w).asIdeal)
      (fun w : A.Place => expOf A.q (A.rootLen n w) k) (fun w _ => hprime w)
      (fun w₁ _ w₂ _ h => hne h) (fun w => (rep w).coeff k)
  refine ⟨⟨z⟩, ?_⟩
  funext w
  rw [← hrep w]
  change batchQuotMk (A.finPlace w) A.q (A.δ_mem w) (A.rootLen n w) ⟨z⟩ =
    batchQuotMk (A.finPlace w) A.q (A.δ_mem w) (A.rootLen n w) (rep w)
  apply Ideal.Quotient.eq.mpr
  intro k
  exact hz k w (Finset.mem_univ w)

/-- If `P_L ∣ D ^ (n * t.denom)`, then `rootQuotHom A n x = 0` implies `modO P_L (x.coeff k) = 0`. -/
lemma modO_eq_zero_of_rootQuotHom_eq_zero {t : GateTree} {D : ℕ} (A : TreeAlphabet K t D) (n : ℕ)
    {P_L : ℕ} (hdvd : P_L ∣ D ^ (n * t.denom)) {x : BatchRing K A.q A.δ}
    (hx : rootQuotHom A n x = 0) (k : Fin A.q) :
    modO P_L (x.coeff k) = 0 := by
  have hpow_fac :
      Ideal.span {((D ^ (n * t.denom) : ℕ) : 𝓞 K)} =
        ∏ i : A.L.ι, (A.L.v i).asIdeal ^ (n * t.denom * A.L.m i) := by
    rw [Nat.cast_pow, ← Ideal.span_singleton_pow, A.L.factor, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm (A.L.m i)]
  have hmem_Dpow : x.coeff k ∈ Ideal.span {((D ^ (n * t.denom) : ℕ) : 𝓞 K)} := by
    rw [hpow_fac, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp only [Ideal.mem_iInf]
      intro i _
      have hi := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx (some i)) k
      change x.coeff k ∈ (A.L.v i).asIdeal ^ expOf A.q (n * t.denom * A.L.m i * A.q) k at hi
      rwa [expOf_mul_q] at hi
    · intro i _ j _ hij
      exact (IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne _ _ (A.L.inj.ne hij)).pow
  have hDpow_dvd : ((D ^ (n * t.denom) : ℕ) : 𝓞 K) ∣ x.coeff k :=
    Ideal.mem_span_singleton.mp hmem_Dpow
  have hPL_dvd : (P_L : 𝓞 K) ∣ x.coeff k :=
    (map_dvd (Nat.castRingHom (𝓞 K)) hdvd).trans hDpow_dvd
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hPL_dvd)

/-- Canonical surjective additive homomorphism `A.RootQuot n →+ (Fin A.q → ModO K P_L)`
factoring `x ↦ (fun k => modO P_L (x.coeff k))` through `rootQuotHom A n`,
whenever `P_L ∣ D ^ (n * t.denom)`. -/
def rootQuotToModO {t : GateTree} {D : ℕ} (A : TreeAlphabet K t D) (n : ℕ)
    (P_L : ℕ) (hdvd : P_L ∣ D ^ (n * t.denom)) :
    A.RootQuot n →+ (Fin A.q → ModO K P_L) where
  toFun y k := modO P_L ((rootQuotHom_surjective A n y).choose.coeff k)
  map_zero' := by
    funext k
    exact modO_eq_zero_of_rootQuotHom_eq_zero A n hdvd
      (rootQuotHom_surjective A n 0).choose_spec k
  map_add' y₁ y₂ := by
    funext k
    have hdiff : rootQuotHom A n
        ((rootQuotHom_surjective A n (y₁ + y₂)).choose -
          ((rootQuotHom_surjective A n y₁).choose + (rootQuotHom_surjective A n y₂).choose)) = 0 := by
      rw [map_sub, map_add, (rootQuotHom_surjective A n (y₁ + y₂)).choose_spec,
        (rootQuotHom_surjective A n y₁).choose_spec, (rootQuotHom_surjective A n y₂).choose_spec,
        sub_self]
    have h0 := modO_eq_zero_of_rootQuotHom_eq_zero A n hdvd hdiff k
    simp only [BatchRing.sub_coeff, BatchRing.add_coeff, map_sub, map_add, sub_eq_zero] at h0
    exact h0

lemma rootQuotToModO_comp {t : GateTree} {D : ℕ} (A : TreeAlphabet K t D) (n : ℕ)
    (P_L : ℕ) (hdvd : P_L ∣ D ^ (n * t.denom)) (x : BatchRing K A.q A.δ) :
    rootQuotToModO A n P_L hdvd (rootQuotHom A n x) = fun k => modO P_L (x.coeff k) := by
  funext k
  have hdiff : rootQuotHom A n
      ((rootQuotHom_surjective A n (rootQuotHom A n x)).choose - x) = 0 := by
    rw [map_sub, (rootQuotHom_surjective A n (rootQuotHom A n x)).choose_spec, sub_self]
  have h0 := modO_eq_zero_of_rootQuotHom_eq_zero A n hdvd hdiff k
  simp only [BatchRing.sub_coeff, map_sub, sub_eq_zero] at h0
  exact h0

lemma rootQuotToModO_surjective {t : GateTree} {D : ℕ} (A : TreeAlphabet K t D) (n : ℕ)
    (P_L : ℕ) (hdvd : P_L ∣ D ^ (n * t.denom)) :
    Function.Surjective (rootQuotToModO A n P_L hdvd) := by
  intro f
  choose x hx using fun k : Fin A.q => modO_surjective (f k)
  refine ⟨rootQuotHom A n ⟨x⟩, ?_⟩
  rw [rootQuotToModO_comp]
  funext k
  exact hx k

/-- `𝓞 K`-module structure on `ModO K P_L` via `modO P_L : 𝓞 K →+* ModO K P_L`. -/
abbrev modOModule (P_L : ℕ) : Module (𝓞 K) (ModO K P_L) :=
  Module.compHom (ModO K P_L) (modO P_L)

/-- Literal coordinate output tap at height `u`. -/
def literalOutput {Z : Type} {q : ℕ} (j : Z) (k : Fin q) (u : ℝ) : Output K (Z × Fin q) :=
  Output.literal (LinearMap.proj (R := 𝓞 K) (j, k)) u

/-- Residue prefix coordinate output tap modulo `P_L` at height `T_P`. -/
def prefixOutput {Z : Type} {q : ℕ} (P_L : ℕ) (j : Z) (k : Fin q) (T_P : ℝ) :
    Output K (Z × Fin q) :=
  letI : Module (𝓞 K) (ModO K P_L) := modOModule P_L
  { Y := ModO K P_L
    f :=
      { toFun := fun v => modO P_L (v (j, k))
        map_add' := fun v w => by simp [map_add]
        map_smul' := fun c v => by
          change modO P_L (c * v (j, k)) = modO P_L c * modO P_L (v (j, k))
          exact map_mul (modO P_L) c (v (j, k)) }
    h := T_P }

/-- Combined full calibration output family: literal tap through `u` and prefix mod `P_L`
through `T_P`, on every packet `j : Z` and coordinate `k : Fin q`. -/
def fullOutputs {Z : Type} {q : ℕ} (P_L : ℕ) (u T_P : ℝ) :
    (Z × Fin q) ⊕ (Z × Fin q) → Output K (Z × Fin q)
  | .inl (j, k) => literalOutput j k u
  | .inr (j, k) => prefixOutput P_L j k T_P

lemma literalOutput_allowed {Z : Type} {q : ℕ} (M' : ℕ) (j : Z) (k : Fin q) (u : ℝ) :
    AllowedOutput M' (literalOutput (K := K) j k u) :=
  Or.inl fun _ hp => Output.literal_good _ _ hp

lemma prefixOutput_allowed {Z : Type} {q : ℕ} {M' P_L : ℕ} (hP : 0 < P_L)
    (hfac : ∀ p ∈ P_L.primeFactors, p ∣ M') (j : Z) (k : Fin q) (T_P : ℝ) :
    AllowedOutput M' (prefixOutput (K := K) P_L j k T_P) := by
  have : NeZero P_L := ⟨hP.ne'⟩
  refine Or.inr ⟨(inferInstance : Finite (ModO K P_L)), fun p hp => ?_⟩
  change p ∈ (Nat.card (ModO K P_L)).primeFactors at hp
  rw [ModO.card] at hp
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ P_L := hp_prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
  exact hfac p (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hP.ne'⟩)

lemma fullOutputs_allowed {Z : Type} {q : ℕ} {M' P_L : ℕ} (hP : 0 < P_L)
    (hfac : ∀ p ∈ P_L.primeFactors, p ∣ M') (u T_P : ℝ)
    (i : (Z × Fin q) ⊕ (Z × Fin q)) :
    AllowedOutput M' (fullOutputs (K := K) P_L u T_P i) := by
  cases i with
  | inl jk => exact literalOutput_allowed M' jk.1 jk.2 u
  | inr jk => exact prefixOutput_allowed hP hfac jk.1 jk.2 T_P

lemma fullOutputs_height {Z : Type} {q : ℕ} (P_L : ℕ) {u T_P H : ℝ}
    (hu : u ≤ T_P) (hT : T_P ≤ H) (i : (Z × Fin q) ⊕ (Z × Fin q)) :
    (fullOutputs (K := K) P_L u T_P i).h ≤ H := by
  cases i with
  | inl _ => exact hu.trans hT
  | inr _ => exact hT

/-- Helper: pullback of a finite product of reads along a local isomorphism splits additively
without triggering `whnf` on concrete `rawBatch` environments. -/
private lemma cost_sup_comap_iso_pi {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {Z : Type} [Fintype Z] {X_x : Type} [Finite X_x] [Nonempty X_x]
    {X_j : Z → Type} [∀ j, Finite (X_j j)] [∀ j, Nonempty (X_j j)]
    {E_x : Env X_x} {E_j : ∀ j : Z, Env (X_j j)}
    (φ : X_x ≃ ∀ j : Z, X_j j) (hφ : E_x.IsIso (Env.pi E_j) φ)
    (F_j : ∀ j : Z, Read L (fun _ => E_j j)) :
    (Finset.univ.sup fun j : Z =>
      (F_j j).comap (B := fun _ => E_x) (fun _ w => φ w j)).cost =
    ∑ j : Z, (F_j j).cost := by
  let R_pi : Read L (fun _ => Env.pi E_j) :=
    Finset.univ.sup fun j : Z => (F_j j).comap (B := fun _ => Env.pi E_j) (fun _ g => g j)
  have hloc_eval (j : Z) : (Env.pi E_j).Local (E_j j) (fun g => g j) := fun _ _ _ h => h j
  have hloc_j (j : Z) : E_x.Local (E_j j) (fun w => φ w j) :=
    fun I' w₁ w₂ h => (hφ I' w₁ w₂).mp h j
  have hcomap :
      (Finset.univ.sup fun j : Z =>
        (F_j j).comap (B := fun _ => E_x) (fun _ w => φ w j)) =
      R_pi.comap (B := fun _ => E_x) (fun _ w => φ w) := by
    refine Read.ext fun W w hw => ?_
    rw [World.sees_finset_sup, World.sees_comap (.of_forall fun _ => hφ.local)]
    dsimp only [R_pi]
    rw [World.sees_finset_sup]
    constructor
    · rintro ⟨_, hall⟩
      refine ⟨hw, hw.map (.of_forall fun _ => hφ.local), fun j hj => ?_⟩
      rw [World.sees_comap (.of_forall fun _ => hloc_eval j)]
      refine ⟨hw.map (.of_forall fun _ => hφ.local), ?_⟩
      exact ((World.sees_comap (.of_forall fun _ => hloc_j j)).mp (hall j hj)).2
    · rintro ⟨_, _, hall⟩
      refine ⟨hw, fun j hj => ?_⟩
      rw [World.sees_comap (.of_forall fun _ => hloc_j j)]
      exact ⟨hw, ((World.sees_comap (.of_forall fun _ => hloc_eval j)).mp (hall j hj)).2⟩
  have hcost_iso : (R_pi.comap (B := fun _ => E_x) (fun _ w => φ w)).cost = R_pi.cost :=
    Read.cost_comap (f := fun _ => φ) (.of_forall fun _ => hφ) R_pi
  rw [hcomap, hcost_iso]
  exact Read.cost_pi (A := fun j _ => E_j j) F_j

set_option maxHeartbeats 1200000 in
/-- **Lower bound on `rawBatch` for `fullOutputs P_L u T_P`** given a product shadow `ra`
produced by `family_of_runs` (independent of `P`, `T_M`, `P_L`, `u`, `T_P`!). -/
theorem rawBatch_full_lower_of_family [Profiles] [Bose] [Degree.SegreTheory]
    {tree : GateTree} {D : ℕ} {η : ℝ} {I : Sector}
    {Z : Type} [Fintype Z] [Nonempty Z]
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (r : Z → ℕ)
    {H : ℝ}
    (run : ∀ j : Z, Run (rawLeafEnv a ta (r j)) a.δ ta H (rawLeafVal a (r j)))
    (ra : Original (rawBatch a ta r).R a.δ ta (fun j p k => (j, p, k)) (fun _ => a.S.M) H)
    (e : ra.U ≃ ∀ j, (run j).U)
    (herr : ra.C.err = ∑ j : Z, (run j).C.err)
    (hiso : ra.E.IsIso (Env.pi fun j => (run j).E) e)
    (hout : ∀ w j k, ra.out w (j, k) = ((run j).y (w.1 j, e w.2 j)).coeff k)
    (hread : ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ),
      ra.C.read L s = Finset.univ.sup fun j : Z =>
        ((run j).C.read L s).comap (B := fun _ => (rawBatch a ta r).A.prod ra.E)
          (fun _ z => (z.1 j, e z.2 j)))
    (P : System K) {T_M : ℝ} {P_L : ℕ} {u T_P : ℝ}
    (hu0 : 0 ≤ u) (huT : u ≤ T_P) (hTH : T_P ≤ H)
    (hPL : 0 < P_L) (hdvd : ∀ j : Z, P_L ∣ D ^ (r j * tree.denom)) :
    let x := rawBatch a ta r
    let idx := fun (j : Z) (p : LeafPath tree) (k : Fin a.q) => (j, p, k)
    let f := fun (_ : Z) => a.S.M
    let m := (Fintype.card Z : ℝ) * a.q * I.mass
    ((∑ j : Z, ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
        (eK K : ℝ) * log (P_L : ℝ) * T_P -
        T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η)) / (Fintype.card Z : ℝ)) -
      ra.C.err / m ≤
      normalized x.R a.δ ta idx f ra P T_M m (fullOutputs P_L u T_P) := by
  intro x idx f m
  have : NeZero P_L := ⟨hPL.ne'⟩
  have hm_pos : 0 < m :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr a.hq)) I.mass_pos
  have hZ_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold normalized relative
  rw [before_rawBatch, map_zero, zero_add, budget_rawBatch, sub_zero]
  have hlhs_eq :
      (∑ j : Z, ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
          (eK K : ℝ) * log (P_L : ℝ) * T_P -
          T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η)) / (Fintype.card Z : ℝ) -
        ra.C.err / m =
      ((∑ j : Z, (I.mass * (a.q : ℝ) * ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
          (eK K : ℝ) * log (P_L : ℝ) * T_P -
          T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η))) - ra.C.err) / m := by
    rw [sub_div, ← Finset.mul_sum]
    congr 1
    have hq_ne : (a.q : ℝ) ≠ 0 := (Nat.cast_pos.mpr a.hq).ne'
    have hI_ne : I.mass ≠ 0 := I.mass_pos.ne'
    have hm_eq : m = (Fintype.card Z : ℝ) * ((a.q : ℝ) * I.mass) := by dsimp only [m]; ring
    rw [hm_eq]
    field_simp [hq_ne, hI_ne, hZ_pos.ne']
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs_eq]
  apply div_le_div_of_nonneg_right _ hm_pos.le
  refine background_net_ge_of_sameTaps P (approx_background ra.C 1) fun L hSame => ?_
  let φ : x.X × ra.U ≃ ∀ j : Z, ((p : LeafPath tree) → (a.leaf (r j) p).α) × (run j).U :=
    { toFun := fun w j => (w.1 j, e w.2 j)
      invFun := fun g => (fun j => (g j).1, e.symm fun j => (g j).2)
      left_inv := fun ⟨w1, w2⟩ => Prod.ext rfl (by simp)
      right_inv := fun g => funext fun j => by simp }
  have hφ_iso : (x.A.prod ra.E).IsIso
      (Env.pi fun j : Z => (rawLeafEnv a ta (r j)).prod (run j).E) φ := by
    intro J w₁ w₂
    exact ⟨fun ⟨h1, h2⟩ j => ⟨h1 j, (hiso J w₁.2 w₂.2).mp h2 j⟩,
      fun h => ⟨fun j => (h j).1, (hiso J w₁.2 w₂.2).mpr fun j => (h j).2⟩⟩
  let R_j (j : Z) : Read L.series (fun _ => (rawLeafEnv a ta (r j)).prod (run j).E) :=
    rawQuotTap a ta (r j) L.series (run j).y u ⊔
      Read.tap (up T_P) (fun _ z k => modO P_L (((run j).y z).coeff k))
  let C_j (j : Z) : Read L.series (fun _ => (rawLeafEnv a ta (r j)).prod (run j).E) :=
    (run j).C.read L.series 1
  have hR_le :
      (Finset.univ.sup fun j : Z =>
        (R_j j).comap (B := fun _ => x.A.prod ra.E) (fun _ w => φ w j)) ≤
      (outputs (fullOutputs P_L u T_P) ra.typed).read L := by
    refine Finset.sup_le fun j _ => ?_
    have hloc_j : (x.A.prod ra.E).Local ((rawLeafEnv a ta (r j)).prod (run j).E) (fun w => φ w j) :=
      fun I' w₁ w₂ h => (hφ_iso I' w₁ w₂).mp h j
    refine Read.le_iff.mpr fun W w hw => ?_
    obtain ⟨hassign, houts⟩ := sees_outputs.mp hw
    refine (World.sees_comap (.of_forall fun _ => hloc_j)).mpr ⟨hassign, ?_⟩
    have hassign_j := hassign.map (.of_forall fun _ => hloc_j)
    refine World.sees_sup.mpr ⟨?_, ?_⟩
    · have hlit_all : W.At (up u) (fun i a' => (run j).y (φ (w i a') j)) := by
        have hvec : W.At (up u) (fun i a' => fun k : Fin a.q => ((run j).y (φ (w i a') j)).coeff k) :=
          World.at_pi.mpr fun k =>
            (houts (.inl (j, k))).congr (.of_forall fun _ => funext fun _ => hout _ j k)
        exact hvec.map (fun _ v => BatchRing.mk v)
      exact World.sees_tap.mpr ⟨hassign_j, hlit_all.map (fun _ x' => rootQuotHom a (r j) x')⟩
    · have hpref_all : W.At (up T_P)
          (fun i a' => fun k : Fin a.q => modO P_L (((run j).y (φ (w i a') j)).coeff k)) :=
        World.at_pi.mpr fun k =>
          (houts (.inr (j, k))).congr (.of_forall fun _ => funext fun _ =>
            congrArg (modO P_L) (hout _ j k))
      exact World.sees_tap.mpr ⟨hassign_j, hpref_all⟩
  have hpi_split (F_j : ∀ j : Z, Read L.series (fun _ => (rawLeafEnv a ta (r j)).prod (run j).E)) :
      (Finset.univ.sup fun j : Z =>
        (F_j j).comap (B := fun _ => x.A.prod ra.E) (fun _ w => φ w j)).cost =
      ∑ j : Z, (F_j j).cost :=
    cost_sup_comap_iso_pi φ hφ_iso F_j
  have hC_eq : ra.C.read L.series 1 =
      Finset.univ.sup fun j : Z =>
        (C_j j).comap (B := fun _ => x.A.prod ra.E) (fun _ w => φ w j) := hread L.series 1
  have hRC_eq :
      (Finset.univ.sup fun j : Z =>
        (R_j j).comap (B := fun _ => x.A.prod ra.E) (fun _ w => φ w j)) ⊔ ra.C.read L.series 1 =
      Finset.univ.sup fun j : Z =>
        (R_j j ⊔ C_j j).comap (B := fun _ => x.A.prod ra.E) (fun _ w => φ w j) := by
    rw [hC_eq]
    have hloc_j (j : Z) : (x.A.prod ra.E).Local ((rawLeafEnv a ta (r j)).prod (run j).E)
        (fun w => φ w j) := fun I' w₁ w₂ h => (hφ_iso I' w₁ w₂).mp h j
    refine Read.ext fun W w hw => ?_
    rw [World.sees_sup, World.sees_finset_sup, World.sees_finset_sup, World.sees_finset_sup]
    constructor
    · rintro ⟨⟨_, hR⟩, ⟨_, hC⟩⟩
      refine ⟨hw, fun j hj => ?_⟩
      rw [World.sees_comap (.of_forall fun _ => hloc_j j), World.sees_sup]
      exact ⟨hw, ((World.sees_comap (.of_forall fun _ => hloc_j j)).mp (hR j hj)).2,
        ((World.sees_comap (.of_forall fun _ => hloc_j j)).mp (hC j hj)).2⟩
    · rintro ⟨_, hRC⟩
      refine ⟨⟨hw, fun j hj => ?_⟩, ⟨hw, fun j hj => ?_⟩⟩
      · rw [World.sees_comap (.of_forall fun _ => hloc_j j)]
        have h := World.sees_sup.mp ((World.sees_comap (.of_forall fun _ => hloc_j j)).mp (hRC j hj)).2
        exact ⟨hw, h.1⟩
      · rw [World.sees_comap (.of_forall fun _ => hloc_j j)]
        have h := World.sees_sup.mp ((World.sees_comap (.of_forall fun _ => hloc_j j)).mp (hRC j hj)).2
        exact ⟨hw, h.2⟩
  have hmono :
      ((Finset.univ.sup fun j : Z =>
          (R_j j ⊔ C_j j).comap (B := fun _ => x.A.prod ra.E) (fun _ w => φ w j)).cost -
        (ra.C.read L.series 1).cost) ≤
      ((outputs (fullOutputs P_L u T_P) ra.typed).read L ⊔ ra.C.read L.series 1).cost -
        (ra.C.read L.series 1).cost := by
    rw [← hRC_eq]
    exact sub_le_sub_right (Read.cost_mono (sup_le_sup_right hR_le _)) _
  have hper_j (j : Z) :
      Asymptotic.const L.U (I.mass * (a.q : ℝ) *
        ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
          (eK K : ℝ) * log (P_L : ℝ) * T_P -
          T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η) - (run j).C.err) ≤
      (R_j j ⊔ C_j j).cost - (C_j j).cost := by
    have hraw := (prop_C1_raw_system P L hSame a ta (r j) (run j).realizes zero_le_one
      (hu0.trans huT) (by simpa only [one_mul] using hTH)).1.1
    rw [one_mul] at hraw
    have htyped_q : ((rawLeafEnv a ta (r j)).prod (run j).E).Typed I
        (fun z => rootQuotHom a (r j) ((run j).y z)) :=
      (run j).realizes.out_typed.post (rootQuotHom a (r j))
    have hup := Probe.mask_upgrade (L := L.series) (I := I) (J := I) le_rfl
      (A := fun _ => (rawLeafEnv a ta (r j)).prod (run j).E)
      (a := up u) (b := up T_P)
      (g := fun _ z => rootQuotHom a (r j) ((run j).y z))
      (.of_forall fun _ => htyped_q) (fun _ _ => by simp only [temp_up]; exact huT)
      (fun _ => rootQuotToModO a (r j) P_L (hdvd j))
      (.of_forall fun _ => rootQuotToModO_surjective a (r j) P_L (hdvd j))
      (Q := Probe.tap (up T_P)) (Probe.tap_mono (fun _ _ => by simp only [temp_up]; exact huT)) le_rfl
    have hcap_Q : (Probe.tap (up T_P) : Probe L.series I (fun _ => a.RootQuot (r j))).cap (up u) =
        Asymptotic.const L.U (I.mass * (T_P - u) * ((a.q : ℝ) * (eK K : ℝ) * a.width (r j))) := by
      rw [Probe.cap, Probe.len_tap, Probe.len_tap, Asymptotic.mk_const, Asymptotic.mk_const,
        ← map_sub, Sector.dot_up, Sector.dot_up, a.log_card_rootQuot (r j)]
      congr 1; ring
    have hcap_M : (Probe.tap (up T_P) : Probe L.series I (fun _ => Fin a.q → ModO K P_L)).cap (up u) =
        Asymptotic.const L.U (I.mass * (T_P - u) * ((a.q : ℝ) * (eK K : ℝ) * log (P_L : ℝ))) := by
      rw [Probe.cap, Probe.len_tap, Probe.len_tap, Asymptotic.mk_const, Asymptotic.mk_const,
        ← map_sub, Sector.dot_up, Sector.dot_up, Nat.card_fun, Nat.card_fin, ModO.card,
        ← pow_mul, Nat.cast_pow, Real.log_pow]
      congr 1; push_cast; ring
    have hmask_eq (h' : ℝ) :
        ((Probe.mask (I := I) I 0 (up h')).read (A := fun _ => (rawLeafEnv a ta (r j)).prod (run j).E)
          (fun _ z => rootQuotHom a (r j) ((run j).y z))) =
        rawQuotTap a ta (r j) L.series (run j).y h' := by
      unfold rawQuotTap
      rw [Probe.mask_self]
      refine Read.ext fun W z hz => ?_
      rw [World.sees_read (.of_forall fun _ => htyped_q), World.has_tap, World.sees_tap]
      exact and_congr_right fun _ => and_iff_right (hz.typed (.of_forall fun _ => htyped_q))
    have hfocus_eq :
        (((Probe.tap (up T_P) : Probe L.series I (fun _ => Fin a.q → ModO K P_L)).focus I 0).read
          (A := fun _ => (rawLeafEnv a ta (r j)).prod (run j).E)
          (fun _ z => rootQuotToModO a (r j) P_L (hdvd j) (rootQuotHom a (r j) ((run j).y z)))) =
        Read.tap (up T_P) (fun _ z k => modO P_L (((run j).y z).coeff k)) := by
      simp_rw [rootQuotToModO_comp]
      have hty_m : ((rawLeafEnv a ta (r j)).prod (run j).E).Typed I
          (fun z k => modO P_L (((run j).y z).coeff k)) :=
        (run j).realizes.out_typed.post (fun b k => modO P_L (b.coeff k))
      rw [Probe.focus_self]
      refine Read.ext fun W z hz => ?_
      rw [World.sees_read (.of_forall fun _ => hty_m), World.has_tap, World.sees_tap]
      exact and_congr_right fun _ => and_iff_right (hz.typed (.of_forall fun _ => hty_m))
    rw [hmask_eq T_P, hmask_eq u, hfocus_eq, hcap_Q, hcap_M, ← map_sub] at hup
    have hup_c := (hup.sup_right (C_j j)).cost
    have hdiff_le :
        (rawQuotTap a ta (r j) L.series (run j).y T_P ⊔ C_j j).cost - (C_j j).cost ≤
        ((R_j j ⊔ C_j j).cost - (C_j j).cost) +
          Asymptotic.const L.U
            (I.mass * (T_P - u) * ((a.q : ℝ) * (eK K : ℝ) * a.width (r j)) -
              I.mass * (T_P - u) * ((a.q : ℝ) * (eK K : ℝ) * log (P_L : ℝ))) := by
      have hsub := sub_le_sub_right hup_c (C_j j).cost
      have hrew : (R_j j ⊔ C_j j).cost + Asymptotic.const L.U
            (I.mass * (T_P - u) * ((a.q : ℝ) * (eK K : ℝ) * a.width (r j)) -
              I.mass * (T_P - u) * ((a.q : ℝ) * (eK K : ℝ) * log (P_L : ℝ))) - (C_j j).cost =
          ((R_j j ⊔ C_j j).cost - (C_j j).cost) +
            Asymptotic.const L.U
              (I.mass * (T_P - u) * ((a.q : ℝ) * (eK K : ℝ) * a.width (r j)) -
                I.mass * (T_P - u) * ((a.q : ℝ) * (eK K : ℝ) * log (P_L : ℝ))) := by abel
      exact hsub.trans_eq hrew
    have hcomb := hraw.trans hdiff_le
    have halg :
        I.mass * (a.q : ℝ) * ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
            (eK K : ℝ) * log (P_L : ℝ) * T_P -
            T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η) - (run j).C.err =
        (T_P * I.mass * ((a.q : ℝ) * (eK K : ℝ) * a.width (r j)) * (1 - rawSatErr a (r j) η) -
            (run j).C.err) -
          (I.mass * (T_P - u) * ((a.q : ℝ) * (eK K : ℝ) * a.width (r j)) -
            I.mass * (T_P - u) * ((a.q : ℝ) * (eK K : ℝ) * log (P_L : ℝ))) := by ring
    rw [halg, map_sub]
    exact sub_le_iff_le_add.mpr hcomb
  have hsum_j :
      Asymptotic.const L.U
        ((∑ j : Z, I.mass * (a.q : ℝ) * ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
            (eK K : ℝ) * log (P_L : ℝ) * T_P -
            T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η)) - ra.C.err) ≤
      (Finset.univ.sup fun j : Z =>
          (R_j j ⊔ C_j j).comap (B := fun _ => x.A.prod ra.E) (fun _ w => φ w j)).cost -
        (ra.C.read L.series 1).cost := by
    rw [hpi_split (fun j => R_j j ⊔ C_j j), hC_eq, hpi_split C_j, ← Finset.sum_sub_distrib,
      herr, ← Finset.sum_sub_distrib, map_sum]
    exact Finset.sum_le_sum fun j _ => hper_j j
  exact hsum_j.trans hmono

set_option maxHeartbeats 1200000 in
/-- **Exact upper bound on `finishAt rs (rawBatch a ta r)` for `fullOutputs P_L u T_P`**
for ANY `rs : List (CorrectedRoute U _)`, ANY shadow `rb`, and ANY real marker height `T_M ≥ u`. -/
theorem finishAt_full_upper [Profiles] [IsGalois ℚ K]
    {k e L_len J M R : ℕ} {u₀ v₀ τ ξ θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L_len J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    {D : ℕ} {η : ℝ} {I : Sector}
    {Z : Type} [Fintype Z] [Nonempty Z]
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I) (r : Z → ℕ)
    (rs : List (CorrectedRoute U (Z × LeafPath tree × Fin a.q)))
    (hε : 0 ≤ ε)
    {H : ℝ} (rb : Original (finishAt rs (rawBatch a ta r)).R a.δ ta
      (fun j p d => (j, p, d)) (fun _ => a.S.M) H)
    (P : System K) {T_M : ℝ} {P_L : ℕ} {u T_P : ℝ}
    (hu0 : 0 ≤ u) (huT : u ≤ T_P) (hTH : T_P ≤ H) (huTM : u ≤ T_M)
    (hPL : 0 < P_L) :
    let x' := finishAt rs (rawBatch a ta r)
    let m := (Fintype.card Z : ℝ) * a.q * I.mass
    normalized x'.R a.δ ta (fun j p d => (j, p, d)) (fun _ => a.S.M) rb P T_M m
        (fullOutputs P_L u T_P) ≤
      ((∑ j : Z, ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
          (eK K : ℝ) * log (P_L : ℝ) * T_P)) / (Fintype.card Z : ℝ)) +
        rb.C.err / m := by
  intro x' m
  have : NeZero P_L := ⟨hPL.ne'⟩
  have hm_pos : 0 < m :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr a.hq)) I.mass_pos
  have hZ_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrhs_eq :
      (∑ j : Z, ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
          (eK K : ℝ) * log (P_L : ℝ) * T_P)) / (Fintype.card Z : ℝ) +
        rb.C.err / m =
      ((∑ j : Z, (a.q : ℝ) * I.mass * u * (eK K : ℝ) * a.width (r j)) +
        m * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ)) + rb.C.err) / m := by
    have hsum :
        ∑ j : Z, ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
            (eK K : ℝ) * log (P_L : ℝ) * T_P) =
          (∑ j : Z, u * (eK K : ℝ) * a.width (r j)) +
            (Fintype.card Z : ℝ) * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ)) := by
      have hterm (j : Z) :
          (eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u + (eK K : ℝ) * log (P_L : ℝ) * T_P =
          u * (eK K : ℝ) * a.width (r j) + (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ)) := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hsum]
    have hsum2 :
        ∑ j : Z, (a.q : ℝ) * I.mass * u * (eK K : ℝ) * a.width (r j) =
          ((a.q : ℝ) * I.mass) * ∑ j : Z, u * (eK K : ℝ) * a.width (r j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum2]
    dsimp only [m]
    field_simp [hZ_pos.ne', (Nat.cast_pos.mpr a.hq).ne', I.mass_pos.ne']
  rw [hrhs_eq]
  unfold normalized relative
  have hgoal :
      (background rb.C 1).net P.C
          ((before x'.R T_M).pull Env.local_fst + outputs (fullOutputs P_L u T_P) rb.typed) ≤
        budget x'.R T_M +
          ((∑ j : Z, (a.q : ℝ) * I.mass * u * (eK K : ℝ) * a.width (r j)) +
            m * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ)) + rb.C.err) := by
    refine background_net_le_of_labs P.C_transfer (approx_background rb.C 1) fun L => ?_
    have hlit_all :
        (Read.tap (up u) (fun _ z => rb.out z) : Read L.series (fun _ => x'.A.prod rb.E)) ⊔
          rb.C.read L.series 1 ≤
        (Read.tap (up u) (fun _ => id) : Read L.series (fun _ => x'.A)).left (fun _ => rb.E) ⊔
          rb.C.read L.series 1 := by
      refine sup_le ?_ le_sup_right
      refine Read.le_iff.mpr fun W z hz => ?_
      have hha := hz.assigns
      have hT := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp (World.sees_sup.mp hz).1).2
      have hch := (World.sees_sup.mp hz).2
      refine World.sees_tap.mpr ⟨hha, World.at_pi.mpr fun jk => ?_⟩
      have hloc_j : (x'.A.prod rb.E).Local (x'.A.prod (rb.packet jk.1).E)
          (fun w => (w.1, rb.proj jk.1 w.2)) :=
        fun _ _ _ h => ⟨h.1, (rb.projects jk.1).1 h.2⟩
      have hch_j := (rb.projects jk.1).2 L.series 1 W z hch
      have hle_j := isTreeShadow_lit_le_tap_id L.series
        (input_typed a.δ x'.R (fun p d => (jk.1, p, d)) a.S.M ta (fun p d => by
          have hsec : ∀ (ls : List (CorrectedRoute U (Z × LeafPath tree × Fin a.q)))
              (cur : MarkerState K (Z × LeafPath tree × Fin a.q)),
              (cur.R (jk.1, p, d)).I = ta.leafSec p →
              ((finishAt ls cur).R (jk.1, p, d)).I = ta.leafSec p := by
            intro ls
            induction ls with
            | nil => intro _ h; exact h
            | cons r0 rs0 ih =>
              intro cur h
              exact ih (r0.endAt cur) ((r0.result_sector r0.order cur _).trans h)
          exact hsec rs (rawBatch a ta r) rfl))
        (rb.packet jk.1).realizes hu0 (huT.trans hTH)
      have hsee_j : W.Sees
          ((Read.tap (up u) (fun _ => id) : Read L.series (fun _ => x'.A)).left
              (fun _ => (rb.packet jk.1).E) ⊔ (rb.packet jk.1).C.read L.series 1)
          (fun i w => ((z i w).1, rb.proj jk.1 (z i w).2)) :=
        World.sees_sup.mpr ⟨(World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr
          ⟨hha.map (.of_forall fun _ => hloc_j), hT⟩, hch_j⟩
      have hout_j := (World.sees_tap.mp (World.sees_sup.mp (hsee_j.mono hle_j)).1).2
      exact hout_j.map (fun _ b => b.coeff jk.2)
    have hub_outputs :
        ((outputs (fullOutputs P_L u T_P) rb.typed).read L).UB
          (Read.tap (up u) (fun _ z => rb.out z))
          (Asymptotic.const L.U (m * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ)))) := by
      unfold outputs
      rw [Test.read_sum]
      have hbase : (Read.tap (up u) (fun _ z => rb.out z) : Read L.series (fun _ => x'.A.prod rb.E)) =
          Finset.univ.sup fun (_ : (Z × Fin a.q) ⊕ (Z × Fin a.q)) =>
            Read.tap (up u) (fun _ z => rb.out z) := by
        have hne : (Finset.univ : Finset ((Z × Fin a.q) ⊕ (Z × Fin a.q))).Nonempty :=
          ⟨.inl (Classical.arbitrary Z, ⟨0, a.hq⟩), Finset.mem_univ _⟩
        exact (Finset.sup_const hne _).symm
      have hcost_sum :
          m * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ)) =
            ∑ i : (Z × Fin a.q) ⊕ (Z × Fin a.q),
              match i with
              | .inl _ => (0 : ℝ)
              | .inr _ => I.mass * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ)) := by
        rw [Fintype.sum_sum_type, Finset.sum_const_zero, zero_add, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        dsimp only [m]; ring
      rw [hcost_sum, map_sum]
      have hub_sup :
          (Finset.univ.sup fun i => ((fullOutputs P_L u T_P i).test rb.typed).read L).UB
            (Finset.univ.sup fun (_ : (Z × Fin a.q) ⊕ (Z × Fin a.q)) =>
              Read.tap (up u) (fun _ z => rb.out z))
            (∑ i : (Z × Fin a.q) ⊕ (Z × Fin a.q), Asymptotic.const L.U
              (match i with
              | .inl _ => (0 : ℝ)
              | .inr _ => I.mass * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ)))) := by
        refine Read.ub_finset_sup fun i _ => ?_
        cases i with
        | inl jk =>
          rw [map_zero]
          refine Read.le_iff_ub_zero.mp ?_
          rw [Output.test_read]
          refine Read.le_iff.mpr fun W w hw => World.sees_tap.mpr
            ⟨hw.assigns, (World.sees_tap.mp hw).2.map (fun _ f' => f' jk)⟩
        | inr jk =>
          rw [Output.test_read]
          have hty_jk : (x'.A.prod rb.E).Typed I (fun z => rb.out z jk) :=
            rb.typed.post (fun f' => f' jk)
          have hup_jk := Read.tapMod_grow (L := L.series) (c := .full I) hty_jk huT hPL.ne'
          have hlhs_eq :
              (Read.tap (up T_P) (fun _ z => (prefixOutput (K := K) P_L jk.1 jk.2 T_P).f (rb.out z)) :
                Read L.series (fun _ => x'.A.prod rb.E)) =
              Read.tapMod (.full I) T_P P_L (fun z => rb.out z jk) := by
            rw [Read.tapMod_ne_zero]
            dsimp only [Cut.full]
            rw [Probe.mask_self]
            refine Read.ext fun W z hz => ?_
            rw [World.sees_tap,
              World.sees_read (f := fun _ y => modO P_L (rb.out y jk))
                (.of_forall fun _ => hty_jk.post (modO P_L)),
              World.has_tap]
            exact and_congr_right fun _ => (and_iff_right (hz.typed (.of_forall fun _ => hty_jk.post _))).symm
          have hrhs_le :
              (Read.tapMod (L := L.series) (A := x'.A.prod rb.E) (.full I) u P_L
                  (fun z => rb.out z jk) : Read L.series (fun _ => x'.A.prod rb.E)) ≤
                Read.tap (up u) (fun _ z => rb.out z) := by
            refine (Read.tapMod_le_tap hty_jk).trans ?_
            exact Read.le_iff.mpr fun W w hw =>
              World.sees_tap.mpr ⟨hw.assigns, (World.sees_tap.mp hw).2.map (fun _ f' => f' jk)⟩
          dsimp only [fullOutputs]
          change (Read.tap (up T_P) (fun _ z => (prefixOutput (K := K) P_L jk.1 jk.2 T_P).f (rb.out z)) :
              Read L.series (fun _ => x'.A.prod rb.E)).UB _ _
          rw [hlhs_eq]
          exact hup_jk.mono le_rfl hrhs_le
      rwa [← hbase] at hub_sup
    have htest_read :
        (((before x'.R T_M).pull Env.local_fst + outputs (fullOutputs P_L u T_P) rb.typed).read L) ⊔
          (background rb.C 1).read L.series =
        ((before x'.R T_M).read L).left (fun _ => rb.E) ⊔
          ((outputs (fullOutputs P_L u T_P) rb.typed).read L ⊔ rb.C.read L.series 1) := by
      rw [Test.read_add, Test.read_pull, sup_assoc]
      rfl
    have hbg_read : (background rb.C 1).read L.series = rb.C.read L.series 1 := rfl
    rw [htest_read, hbg_read]
    have hstep1 :
        (((before x'.R T_M).read L).left (fun _ => rb.E) ⊔
            ((outputs (fullOutputs P_L u T_P) rb.typed).read L ⊔ rb.C.read L.series 1)).cost ≤
        (((Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L).left (fun _ => rb.E)) ⊔
            rb.C.read L.series 1).cost +
          Asymptotic.const L.U (m * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ))) := by
      have hub1 := (hub_outputs.sup_right (rb.C.read L.series 1)).sup_left
        (((before x'.R T_M).read L).left (fun _ => rb.E))
      have hle_rhs :
          ((before x'.R T_M).read L).left (fun _ => rb.E) ⊔
            (Read.tap (up u) (fun _ z => rb.out z) ⊔ rb.C.read L.series 1) ≤
          ((Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L).left (fun _ => rb.E)) ⊔
            rb.C.read L.series 1 := by
        unfold Read.left
        rw [Read.comap_sup (.of_forall fun _ => Env.local_fst)]
        calc ((before x'.R T_M).read L).comap (fun _ => Prod.fst) ⊔
              (Read.tap (up u) (fun _ z => rb.out z) ⊔ rb.C.read L.series 1)
            ≤ ((before x'.R T_M).read L).comap (fun _ => Prod.fst) ⊔
              ((Read.tap (up u) (fun _ => id) : Read L.series (fun _ => x'.A)).comap (fun _ => Prod.fst) ⊔
                rb.C.read L.series 1) := sup_le_sup_left hlit_all _
          _ = ((Read.tap (up u) (fun _ => id) : Read L.series (fun _ => x'.A)).comap (fun _ => Prod.fst) ⊔
                ((before x'.R T_M).read L).comap (fun _ => Prod.fst)) ⊔ rb.C.read L.series 1 := by
              rw [sup_left_comm, sup_assoc]
      exact (hub1.mono le_rfl hle_rhs).cost
    have hshad_ub := (rb.C.shadowExt L.series zero_le_one).cost_le
      (Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L)
    have hshad_lb := (rb.C.shadowExt L.series zero_le_one).cost_ge ⊥
    rw [one_mul, one_mul, map_add] at hshad_ub
    rw [Read.comap_bot (.of_forall fun _ => Env.local_fst), bot_sup_eq,
      Read.cost_bot, zero_add, one_mul] at hshad_lb
    have hshad_diff :
        (((Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L).left (fun _ => rb.E)) ⊔
            rb.C.read L.series 1).cost - (rb.C.read L.series 1).cost ≤
        (Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L).cost +
          Asymptotic.const L.U rb.C.err := by
      unfold Read.left
      have h1 := sub_le_sub hshad_ub hshad_lb
      have h2 : (Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L).cost +
            (Asymptotic.const L.U rb.C.seed + Asymptotic.const L.U rb.C.err) -
            Asymptotic.const L.U rb.C.seed =
          (Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L).cost +
            Asymptotic.const L.U rb.C.err := by abel
      exact h1.trans_eq h2
    have hraise := cost_tap_sup_before_sub_budget L x'.R hu0 huTM
    have htele := tap_id_sub_budget_finishAt L.series rs (rawBatch a ta r) hε hu0
    have hraw_tap := tap_id_rawBatch_cost L.series a ta r hu0
    have hraw_bud := budget_rawBatch a ta r u
    rw [hraw_tap, hraw_bud, map_zero, sub_zero] at htele
    have hR0 :
        (Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L).cost ≤
          Asymptotic.const L.U (budget x'.R T_M) +
            Asymptotic.const L.U (∑ j : Z, (a.q : ℝ) * I.mass * u * (eK K : ℝ) * a.width (r j)) :=
      sub_le_iff_le_add'.mp (hraise.trans htele)
    have hsub1 :
        (((before x'.R T_M).read L).left (fun _ => rb.E) ⊔
            ((outputs (fullOutputs P_L u T_P) rb.typed).read L ⊔ rb.C.read L.series 1)).cost -
          (rb.C.read L.series 1).cost ≤
        (((Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L).left (fun _ => rb.E)) ⊔
            rb.C.read L.series 1).cost - (rb.C.read L.series 1).cost +
          Asymptotic.const L.U (m * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ))) := by
      have h := sub_le_sub_right hstep1 (rb.C.read L.series 1).cost
      have heq : (((Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L).left
              (fun _ => rb.E)) ⊔ rb.C.read L.series 1).cost +
            Asymptotic.const L.U (m * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ))) -
            (rb.C.read L.series 1).cost =
          (((Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L).left
              (fun _ => rb.E)) ⊔ rb.C.read L.series 1).cost -
            (rb.C.read L.series 1).cost +
            Asymptotic.const L.U (m * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ))) := by abel
      exact h.trans_eq heq
    have hfin :
        (((before x'.R T_M).read L).left (fun _ => rb.E) ⊔
            ((outputs (fullOutputs P_L u T_P) rb.typed).read L ⊔ rb.C.read L.series 1)).cost -
          (rb.C.read L.series 1).cost ≤
        (Asymptotic.const L.U (budget x'.R T_M) +
            Asymptotic.const L.U (∑ j : Z, (a.q : ℝ) * I.mass * u * (eK K : ℝ) * a.width (r j))) +
          Asymptotic.const L.U rb.C.err +
          Asymptotic.const L.U (m * (T_P - u) * ((eK K : ℝ) * log (P_L : ℝ))) := by
      have h1 : (((Read.tap (up u) (fun _ => id) ⊔ (before x'.R T_M).read L).left (fun _ => rb.E)) ⊔
              rb.C.read L.series 1).cost - (rb.C.read L.series 1).cost ≤
            (Asymptotic.const L.U (budget x'.R T_M) +
              Asymptotic.const L.U (∑ j : Z, (a.q : ℝ) * I.mass * u * (eK K : ℝ) * a.width (r j))) +
            Asymptotic.const L.U rb.C.err :=
        hshad_diff.trans (add_le_add hR0 le_rfl)
      exact hsub1.trans (add_le_add h1 le_rfl)
    simp only [map_add]
    refine hfin.trans_eq ?_
    abel
  apply div_le_div_of_nonneg_right _ hm_pos.le
  linarith only [hgoal]

set_option maxHeartbeats 1500000 in
/-- **Quantitative Lemma `lem:C4-full` (`spectral-main.tex` L10249–10311)** for ANY descending
subprogram `rs` of length `g₀ ≤ L` and ANY independent batch `Z` with raw indices `r : Z → ℕ`! -/
theorem lem_C4_full_quantitative [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K]
    {k e L J M R D : ℕ} {u₀ v₀ τ ξ C θ δ W G ε C₀ η : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)} {I : Sector}
    {U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε}
    {H₀ D₁ D₂ : Polynomial ℝ}
    (hPB : ProgramBounds U tree (tree.numLeaves : ℝ) H₀ D₁ D₂)
    (hε : 0 ≤ ε)
    (hM : 0 < M) (hbad_M : M.primeFactors ⊆ bad)
    {p₀ : ℕ} (hp₀ : Nat.Prime p₀) (hbad_p₀ : p₀ ∈ bad) (hR_p₀ : R < p₀)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    {Z : Type} [Fintype Z] [Nonempty Z] (r : Z → ℕ)
    (hr : ∀ j, a.width (r j) + log (max 1 (a.C + a.B)) ≤ H₀.eval G)
    (shift : LeafPath tree → ℝ) (hshift : ∀ p, ShiftOK C G ε (shift p))
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))
    (g₀ : ℕ) (hg₀ : g₀ ≤ L) :
    let x := rawBatch a ta r
    let rs := subprogram U (fun y : Z × LeafPath tree × Fin a.q => y.2.1) shift candidate symbol g₀
    let x' := finishAt rs x
    let idx := fun (j : Z) (p : LeafPath tree) (d : Fin a.q) => (j, p, d)
    let f := fun (_ : Z) => a.S.M
    let m := (Fintype.card Z : ℝ) * a.q * I.mass
    ∃ rb : Original x'.R a.δ ta idx f (G ^ 250),
      rb.C.err ≤ exp (-G) * m / 2 ∧
      ∀ (P : System K) {P_L : ℕ} {u T_P : ℝ},
        0 ≤ u → u ≤ T_P → T_P ≤ G ^ 250 →
        0 < P_L → (∀ p ∈ P_L.primeFactors, p ∣ M * p₀) →
        (∀ j, P_L ∣ D ^ (r j * tree.denom)) →
        let avgW := (∑ j : Z, a.width (r j)) / (Fintype.card Z : ℝ)
        let target := (eK K : ℝ) * (avgW - log (P_L : ℝ)) * u + (eK K : ℝ) * log (P_L : ℝ) * T_P
        let satLoss := (∑ j : Z, T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η) /
          (Fintype.card Z : ℝ)
        target - (totalLoss A k e D₁ D₂ G + satLoss + exp (-G) / 2) ≤
          normalized x'.R a.δ ta idx f rb P (G ^ 300) m (fullOutputs P_L u T_P) ∧
        normalized x'.R a.δ ta idx f rb P (G ^ 300) m (fullOutputs P_L u T_P) ≤
          target + exp (-G) / 2 := by
  intro x rs x' idx f m
  have hg : 0 ≤ G := (Nat.cast_nonneg L).trans_eq hPB.gap
  have hH_nn : 0 ≤ G ^ 250 := pow_nonneg hg 250
  have hTM_nn : 0 ≤ G ^ 300 := pow_nonneg hg 300
  have hm_pos : 0 < m :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr a.hq)) I.mass_pos
  have hZ_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hH_le_TM : G ^ 250 ≤ G ^ 300 := by
    have h1 : (1 : ℝ) ≤ 3 ^ tree.height := one_le_pow₀ (by norm_num)
    exact (le_mul_of_one_le_left hH_nn h1).trans hPB.depth
  -- Build per-packet raw runs with total error ≤ `exp (-G) * m / 2`.
  have hrun_err : 0 < exp (-G) * m / (2 * ((Fintype.card Z : ℝ) + 1)) := by positivity
  choose run hrun using fun j : Z =>
    run_exists (ta := ta) (rawLeafVal_typed a ta (r j)) hH_nn hrun_err
  have hsum_err : ∑ j : Z, (run j).C.err ≤ exp (-G) * m / 2 := by
    refine (Finset.sum_le_sum fun j _ => hrun j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hZle : (Fintype.card Z : ℝ) ≤ (Fintype.card Z : ℝ) + 1 := by linarith
    refine (mul_le_mul_of_nonneg_right hZle hrun_err.le).trans_eq ?_
    have hne : (Fintype.card Z : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  obtain ⟨ra, e_ra, herr_ra, hiso_ra, hout_ra, hread_ra⟩ := family_of_runs run
  have hra_err : ra.C.err ≤ exp (-G) * m / 2 := herr_ra.le.trans hsum_err
  have havg_eq (P_L : ℕ) (u T_P : ℝ) :
      (∑ j : Z, ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
          (eK K : ℝ) * log (P_L : ℝ) * T_P)) / (Fintype.card Z : ℝ) =
      (eK K : ℝ) * ((∑ j : Z, a.width (r j)) / (Fintype.card Z : ℝ) - log (P_L : ℝ)) * u +
        (eK K : ℝ) * log (P_L : ℝ) * T_P := by
    have hterm (j : Z) :
        (eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u + (eK K : ℝ) * log (P_L : ℝ) * T_P =
        ((eK K : ℝ) * u) * a.width (r j) +
          ((eK K : ℝ) * log (P_L : ℝ) * T_P - (eK K : ℝ) * log (P_L : ℝ) * u) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hZ_pos.ne']
    ring
  have hloss_nn : 0 ≤ totalLoss A k e D₁ D₂ G := by
    unfold totalLoss Period.loss roundingError maxSteps
    positivity
  rcases eq_or_lt_of_le (Nat.zero_le g₀) with rfl | hg0_pos
  · -- `g₀ = 0`: `rs = []`, `x' = x`, take `rb = ra`.
    refine ⟨ra, hra_err, fun P P_L u T_P hu0 huT hTH hPL _ hdvd => ?_⟩
    dsimp only
    have hlow := rawBatch_full_lower_of_family a ta r run ra e_ra herr_ra hiso_ra hout_ra hread_ra
      P (T_M := G ^ 300) hu0 huT hTH hPL hdvd
    have hup := finishAt_full_upper U a ta r rs hε ra P (T_M := G ^ 300) hu0 huT hTH
      ((huT.trans hTH).trans hH_le_TM) hPL
    have herr_div : ra.C.err / m ≤ exp (-G) / 2 := by
      have h1 := div_le_div_of_nonneg_right hra_err hm_pos.le
      refine h1.trans_eq ?_
      field_simp [hm_pos.ne']
    have hsplit_sum :
        (∑ j : Z, ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
            (eK K : ℝ) * log (P_L : ℝ) * T_P -
            T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η)) / (Fintype.card Z : ℝ) =
        ((eK K : ℝ) * ((∑ j : Z, a.width (r j)) / (Fintype.card Z : ℝ) - log (P_L : ℝ)) * u +
            (eK K : ℝ) * log (P_L : ℝ) * T_P) -
          (∑ j : Z, T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η) / (Fintype.card Z : ℝ) := by
      rw [Finset.sum_sub_distrib, sub_div, havg_eq]
    dsimp only [x, x', idx, f, m, rs, subprogram, List.take, finishAt] at hlow hup herr_div ⊢
    rw [hsplit_sum] at hlow
    rw [havg_eq] at hup
    have hlow' :
        ((eK K : ℝ) * ((∑ j : Z, a.width (r j)) / (Fintype.card Z : ℝ) - log (P_L : ℝ)) * u +
            (eK K : ℝ) * log (P_L : ℝ) * T_P) -
          (∑ j : Z, T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η) / (Fintype.card Z : ℝ) -
          ra.C.err / (↑(Fintype.card Z) * ↑a.q * I.mass) ≤
        normalized (rawBatch a ta r).R a.δ ta (fun j p d => (j, p, d)) (fun _ => a.S.M) ra P
          (G ^ 300) (↑(Fintype.card Z) * ↑a.q * I.mass) (fullOutputs P_L u T_P) := hlow
    have hup' :
        normalized (rawBatch a ta r).R a.δ ta (fun j p d => (j, p, d)) (fun _ => a.S.M) ra P
          (G ^ 300) (↑(Fintype.card Z) * ↑a.q * I.mass) (fullOutputs P_L u T_P) ≤
        ((eK K : ℝ) * ((∑ j : Z, a.width (r j)) / (Fintype.card Z : ℝ) - log (P_L : ℝ)) * u +
            (eK K : ℝ) * log (P_L : ℝ) * T_P) +
          ra.C.err / (↑(Fintype.card Z) * ↑a.q * I.mass) := hup
    exact ⟨by linarith only [hlow', herr_div, hloss_nn], by linarith only [hup', herr_div]⟩
  · -- `0 < g₀`: `rs ≠ []`, pick `rb` via `ready_of_tags` and connect via `sequence_between`!
    have hsec_x' : ∀ j p d, (x'.R (idx j p d)).I = ta.leafSec p := by
      intro j p d
      have hpres : ∀ (ls : List (CorrectedRoute U (Z × LeafPath tree × Fin a.q)))
          (cur : MarkerState K (Z × LeafPath tree × Fin a.q)),
          (cur.R (idx j p d)).I = ta.leafSec p → ((finishAt ls cur).R (idx j p d)).I = ta.leafSec p := by
        intro ls
        induction ls with
        | nil => intro _ h; exact h
        | cons r0 rs0 ih =>
          intro cur h
          exact ih (r0.endAt cur) ((r0.result_sector r0.order cur _).trans h)
      exact hpres rs x rfl
    obtain ⟨rb, hrb_err⟩ := ready_of_tags a.δ f x' (ta := ta) (idx := idx) (H := G ^ 250)
      (m := m) (G := G) hH_nn hm_pos hsec_x'
    refine ⟨rb, hrb_err, fun P P_L u T_P hu0 huT hTH hPL hfac hdvd => ?_⟩
    dsimp only
    have hrs_len : rs.length = g₀ := subprogram_length U _ shift candidate symbol hg₀
    have hrs_ne : rs ≠ [] := by intro h; rw [h, List.length_nil] at hrs_len; omega
    have hrs_le_G : (rs.length : ℝ) ≤ G := by
      rw [hrs_len, ← hPB.gap]; exact_mod_cast hg₀
    have hmass : (∑ y, (x.R y).I.mass) ≤ (tree.numLeaves : ℝ) * m := by
      change (∑ y : Z × LeafPath tree × Fin a.q, (ta.leafSec y.2.1).mass) ≤ _
      simp only [ta.leafSec_mass, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, LeafPath.card_eq_numLeaves, Nat.cast_mul]
      rw [← ta.sec_mass]
      exact le_of_eq (by dsimp only [m]; ring)
    have hsig : Signal x (H₀.eval G) :=
      fun y ρ w => (raw_signal a ta (r y.1) y.2 ρ (w y.1)).trans (hr y.1)
    let j₀ : Z := Classical.arbitrary Z
    have hH0_nn : 0 ≤ H₀.eval G := (raw_bound_nonneg a (r j₀)).trans (hr j₀)
    have hsizes : AllSizes (G ^ 300) m D₁ D₂ rs x :=
      hPB.sizes rs hrs_le_G x (fun _ => rfl) m hm_pos.le hmass hH0_nn hsig
    have hbounds : ∀ r0 ∈ rs, r0.Bounds C (G ^ 300) (roundingError A k e) := fun r0 hr0 =>
      program_bounds U _ shift candidate symbol hshift hTM_nn hPB.cap hPB.rounding r0
        (subprogram_mem_program U _ shift candidate symbol g₀ hr0)
    have hmasks : ∀ r0 ∈ rs, ∃ action : (LeafPath tree × Fin e) → LeafPath tree → Prop,
        ∀ f' j b d, r0.active f' (idx j b d) ↔ action f' b := fun r0 hr0 =>
      program_masks U _ shift candidate symbol (fun _ _ _ => rfl) r0
        (subprogram_mem_program U _ shift candidate symbol g₀ hr0)
    have hold : ∀ r0 ∈ rs, ∀ y z, r0.Earlier C r0.order.head? ((x.R y).old z).D :=
      fun _ _ _ z => False.elim (Nat.not_lt_zero z.val z.isLt)
    have herr_nn : 0 ≤ roundingError A k e G := by
      unfold roundingError; positivity
    have hseq := sequence_between rs x hrs_ne
      (subprogram_descending U _ shift candidate symbol g₀)
      hbounds hold (fun _ _ _ => rfl) hmasks hsizes a.δ f hH_nn hPB.depth hm_pos herr_nn
      ra rb hra_err hrb_err P _ (fullOutputs P_L u T_P)
      (fun i p hp => visits_good_extra rs hM hbad_M hp₀ hbad_p₀ hR_p₀ _
        (fullOutputs_allowed hPL hfac u T_P i) hp)
      (fun i => fullOutputs_height P_L huT hTH i)
    have hsteps : (costSteps rs : ℝ) ≤ maxSteps (LeafPath tree × Fin e) k e G := by
      refine (Nat.cast_le.mpr (costSteps_le rs)).trans ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hrs_le_G (Nat.cast_nonneg _)
    have hloss_step : (costSteps rs : ℝ) * Period.loss D₁ D₂ (roundingError A k e) G ≤
        totalLoss A k e D₁ D₂ G :=
      mul_le_mul_of_nonneg_right hsteps (by unfold Period.loss roundingError; positivity)
    have hlow := rawBatch_full_lower_of_family a ta r run ra e_ra herr_ra hiso_ra hout_ra hread_ra
      P (T_M := G ^ 300) hu0 huT hTH hPL hdvd
    have hup := finishAt_full_upper U a ta r rs hε rb P (T_M := G ^ 300) hu0 huT hTH
      ((huT.trans hTH).trans hH_le_TM) hPL
    have hra_div : ra.C.err / m ≤ exp (-G) / 2 := by
      refine (div_le_div_of_nonneg_right hra_err hm_pos.le).trans_eq ?_
      field_simp [hm_pos.ne']
    have hrb_div : rb.C.err / m ≤ exp (-G) / 2 := by
      refine (div_le_div_of_nonneg_right hrb_err hm_pos.le).trans_eq ?_
      field_simp [hm_pos.ne']
    have hsplit_sum :
        (∑ j : Z, ((eK K : ℝ) * (a.width (r j) - log (P_L : ℝ)) * u +
            (eK K : ℝ) * log (P_L : ℝ) * T_P -
            T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η)) / (Fintype.card Z : ℝ) =
        ((eK K : ℝ) * ((∑ j : Z, a.width (r j)) / (Fintype.card Z : ℝ) - log (P_L : ℝ)) * u +
            (eK K : ℝ) * log (P_L : ℝ) * T_P) -
          (∑ j : Z, T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η) / (Fintype.card Z : ℝ) := by
      rw [Finset.sum_sub_distrib, sub_div, havg_eq]
    dsimp only [x, x', idx, f, m] at hlow hup hseq hra_div hrb_div ⊢
    rw [hsplit_sum] at hlow
    rw [havg_eq] at hup
    have hlow' :
        ((eK K : ℝ) * ((∑ j : Z, a.width (r j)) / (Fintype.card Z : ℝ) - log (P_L : ℝ)) * u +
            (eK K : ℝ) * log (P_L : ℝ) * T_P) -
          (∑ j : Z, T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η) / (Fintype.card Z : ℝ) -
          ra.C.err / (↑(Fintype.card Z) * ↑a.q * I.mass) ≤
        normalized (rawBatch a ta r).R a.δ ta (fun j p d => (j, p, d)) (fun _ => a.S.M) ra P
          (G ^ 300) (↑(Fintype.card Z) * ↑a.q * I.mass) (fullOutputs P_L u T_P) := hlow
    exact ⟨by linarith only [hlow', hseq, hloss_step, hra_div], by linarith only [hup, hrb_div]⟩

/-- **Prior saturation (`thm:C(2)`, `u = 0` in `lem:C4-full`)**:
with `u = 0`, the literal tap vanishes and the cost of markers + prefix mod `P_L` through `T_P`
is `e (log P_L) T_P` up to the explicit quantitative error. -/
theorem prior_saturation_quantitative [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K]
    {k e L J M R D : ℕ} {u₀ v₀ τ ξ C θ δ W G ε C₀ η : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)} {I : Sector}
    {U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε}
    {H₀ D₁ D₂ : Polynomial ℝ}
    (hPB : ProgramBounds U tree (tree.numLeaves : ℝ) H₀ D₁ D₂)
    (hε : 0 ≤ ε)
    (hM : 0 < M) (hbad_M : M.primeFactors ⊆ bad)
    {p₀ : ℕ} (hp₀ : Nat.Prime p₀) (hbad_p₀ : p₀ ∈ bad) (hR_p₀ : R < p₀)
    (a : TreeAlphabet K tree D) (ta : TreeAngle tree η I)
    {Z : Type} [Fintype Z] [Nonempty Z] (r : Z → ℕ)
    (hr : ∀ j, a.width (r j) + log (max 1 (a.C + a.B)) ≤ H₀.eval G)
    (shift : LeafPath tree → ℝ) (hshift : ∀ p, ShiftOK C G ε (shift p))
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))
    (g₀ : ℕ) (hg₀ : g₀ ≤ L) :
    let x := rawBatch a ta r
    let rs := subprogram U (fun y : Z × LeafPath tree × Fin a.q => y.2.1) shift candidate symbol g₀
    let x' := finishAt rs x
    let idx := fun (j : Z) (p : LeafPath tree) (d : Fin a.q) => (j, p, d)
    let f := fun (_ : Z) => a.S.M
    let m := (Fintype.card Z : ℝ) * a.q * I.mass
    ∃ rb : Original x'.R a.δ ta idx f (G ^ 250),
      rb.C.err ≤ exp (-G) * m / 2 ∧
      ∀ (P : System K) {P_L : ℕ} {T_P : ℝ},
        0 ≤ T_P → T_P ≤ G ^ 250 →
        0 < P_L → (∀ p ∈ P_L.primeFactors, p ∣ M * p₀) →
        (∀ j, P_L ∣ D ^ (r j * tree.denom)) →
        let satLoss := (∑ j : Z, T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η) /
          (Fintype.card Z : ℝ)
        (eK K : ℝ) * log (P_L : ℝ) * T_P - (totalLoss A k e D₁ D₂ G + satLoss + exp (-G) / 2) ≤
          normalized x'.R a.δ ta idx f rb P (G ^ 300) m (fullOutputs P_L 0 T_P) ∧
        normalized x'.R a.δ ta idx f rb P (G ^ 300) m (fullOutputs P_L 0 T_P) ≤
          (eK K : ℝ) * log (P_L : ℝ) * T_P + exp (-G) / 2 := by
  obtain ⟨rb, hrb, hcal⟩ := lem_C4_full_quantitative hPB hε hM hbad_M hp₀ hbad_p₀ hR_p₀
    a ta r hr shift hshift candidate symbol g₀ hg₀
  refine ⟨rb, hrb, fun P P_L T_P hT0 hTH hPL hfac hdvd => ?_⟩
  simpa only [mul_zero, zero_add] using hcal P le_rfl hT0 hTH hPL hfac hdvd

/-- Helper: `exp (- (log G)^2 / 2)` multiplied by any polynomial power decays faster than
every inverse power of `G` (hence is `Negligible`). -/
lemma negligible_pow_mul_exp_neg_log_sq_div_two (N : ℕ) :
    Negligible (fun G : ℝ => G ^ N * exp (-((log G) ^ 2 / 2))) := by
  intro A
  have hrewrite : ∀ᶠ G : ℝ in atTop,
      (G ^ N * exp (-((log G) ^ 2 / 2))) * G ^ A =
        exp (-(log G * (log G / 2 - (N + A : ℝ)))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with G hG
    have h1 : G ^ N * G ^ A = exp (log G * (N + A : ℝ)) := by
      rw [← pow_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hG]
      congr 1; push_cast; ring
    calc (G ^ N * exp (-((log G) ^ 2 / 2))) * G ^ A
        = (G ^ N * G ^ A) * exp (-((log G) ^ 2 / 2)) := by ring
      _ = exp (log G * (N + A : ℝ)) * exp (-((log G) ^ 2 / 2)) := by rw [h1]
      _ = exp (-(log G * (log G / 2 - (N + A : ℝ)))) := by rw [← Real.exp_add]; congr 1; ring
  refine Tendsto.congr' (EventuallyEq.symm hrewrite) ?_
  refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * ((N + A : ℝ) + 1)))]
    with G hG
  have h0 : (0 : ℝ) ≤ log G := by linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) A]
  nlinarith

/-- Elementary bound `(1 + x) ^ h - 1 ≤ 2 ^ h * x` for `0 ≤ x ≤ 1`. -/
lemma pow_one_add_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h : ℕ) :
    (1 + x) ^ h - 1 ≤ (2 : ℝ) ^ h * x := by
  induction h with
  | zero => simp [hx0]
  | succ h ih =>
    have hpow : (1 + x) ^ h ≤ (2 : ℝ) ^ h := pow_le_pow_left₀ (by linarith) (by linarith) h
    have hstep : (1 + x) ^ (h + 1) - 1 = ((1 + x) ^ h - 1) + x * (1 + x) ^ h := by ring
    rw [hstep, pow_succ]
    have hmul : x * (1 + x) ^ h ≤ x * (2 : ℝ) ^ h := mul_le_mul_of_nonneg_left hpow hx0
    linarith only [ih, hmul]

set_option maxHeartbeats 1500000 in
/-- **Asymptotic Lemma `lem:C4-full` (`spectral-main.tex` §7.4 L10249–10311)**:
from `HasPacketComparison K`, choosing `m_batch = ⌈exp ((log G)^2)⌉₊` and
`η = exp (-(log G)^4)` with `ta = TreeAngle.ofSmall tree ...`, the full calibration error
for literal tap at `u` and prefix mod `P_L` at `T_P` (`0 ≤ u ≤ T_P ≤ G^250`) is `Negligible`
(uniformly in the pricing system `P`, batch `Z`, raw indices `r j ≤ l^100`, subprogram
length `g₀ ≤ l`, candidates, symbols, `P_L`, `u`, `T_P`)! -/
theorem lem_C4_full [Profiles] [Bose] [Degree.SegreTheory] [IsGalois ℚ K]
    (hComp : HasPacketComparison K)
    {tree : GateTree} {k e : ℕ} (σ : Fin e ≃ Gal(K/ℚ)) (M D : ℕ)
    (hM : 0 < M) (hD : 1 < D) (hDM : D ∣ M)
    (slack : ℝ) (hslack : 0 < slack)
    (A : LeafPath tree × Fin e → ℕ → Finset Band)
    (hd : ∀ a i, i ≤ k → PatternInput.Apart (A a i)) (h0 : ∀ a, A a 0 = ∅) :
    ∃ (b R : ℕ) (C₀ θ δ : ℝ) (H₀ D₁ D₂ : Polynomial ℝ) (errCal : ℝ → ℝ),
      0 < b ∧ 0 ≤ C₀ ∧ 0 < θ ∧ 0 < δ ∧
      Negligible errCal ∧
      Negligible (totalLoss A k e D₁ D₂) ∧
      (∀ p : LeafPath tree, Negligible (momentError K k e C₀ p)) ∧
      ∀ᶠ l : ℕ in atTop,
        let G := (l : ℝ)
        let t := log G
        let u₀ := t ^ 8
        let W := ((k : ℝ) + 2) * u₀
        let ε := exp (-(t ^ 2))
        let η := exp (-(t ^ 4))
        0 < η ∧ 16 * ((tree.height : ℝ) + 2) ^ 2 * η ≤ 1 ∧ 2 * (tree.height : ℝ) * η ≤ ε ∧
        ∃ (q : RawSplit K)
          (U : CorrectedAssembly A k l (l ^ 2) (insert q.v.resPrime.val M.primeFactors)
            (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ (G ^ 6) (ε / 100) (exp (-(t ^ 3))) W G ε)
          (a : TreeAlphabet K tree D)
          (ta : TreeAngle tree η (sectorAt η 0)),
          R < q.v.resPrime.val ∧ M < q.v.resPrime.val ∧ t ^ 3 ≤ q.lp ∧ q.lp ≤ t ^ 3 + 1 ∧
          ProgramBounds U tree tree.numLeaves H₀ D₁ D₂ ∧
          a.v₀ = q.v ∧ a.ε = slack ∧ G ^ 90 ≤ a.width (l ^ 100) ∧
          (∀ n : ℕ, n ≤ l ^ 100 → a.width n + log (max 1 (a.C + a.B)) ≤ H₀.eval G) ∧
          ∀ (shift : LeafPath tree → ℝ), (∀ p, |shift p| ≤ G / 2) →
            ∀ (candidate : Fin l → Fin (l ^ 2)) (symbol : Fin l → Fin (k + 1)),
              (∀ n : ℕ, G ^ 90 ≤ a.width n → ∀ p : LeafPath tree,
                let xs := program U (Prod.fst : LeafPath tree × Fin a.q → LeafPath tree)
                  shift candidate symbol
                let Ω := p.share * a.width n + nominalLength U symbol p / (e : ℝ)
                packetRms (finishAt xs (rawState a ta n)) (fun j => (p, j)) ≤
                  exp (Ω + sphereTerm K + slack + momentError K k e C₀ p G)) ∧
              ∀ {Z : Type} [Fintype Z] [Nonempty Z] (r : Z → ℕ), (∀ j, r j ≤ l ^ 100) →
                ∀ (g₀ : ℕ), g₀ ≤ l →
                  let x := rawBatch a ta r
                  let rs := subprogram U (fun y : Z × LeafPath tree × Fin a.q => y.2.1)
                    shift candidate symbol g₀
                  let x' := finishAt rs x
                  let idx := fun (j : Z) (p : LeafPath tree) (d : Fin a.q) => (j, p, d)
                  let f := fun (_ : Z) => a.S.M
                  let m := (Fintype.card Z : ℝ) * a.q * (sectorAt η 0).mass
                  ∃ rb : Original x'.R a.δ ta idx f (G ^ 250),
                    rb.C.err ≤ exp (-G) * m / 2 ∧
                    ∀ (P : System K) {P_L : ℕ} {u T_P : ℝ},
                      0 ≤ u → u ≤ T_P → T_P ≤ G ^ 250 →
                      0 < P_L → (∀ p ∈ P_L.primeFactors, p ∣ M * q.v.resPrime.val) →
                      (∀ j, P_L ∣ D ^ (r j * tree.denom)) →
                      let avgW := (∑ j : Z, a.width (r j)) / (Fintype.card Z : ℝ)
                      let target := (eK K : ℝ) * (avgW - log (P_L : ℝ)) * u +
                        (eK K : ℝ) * log (P_L : ℝ) * T_P
                      |normalized x'.R a.δ ta idx f rb P (G ^ 300) m (fullOutputs P_L u T_P) -
                        target| ≤ errCal G := by
  obtain ⟨b, R, C₀, θ, δ, H₀, D₁, D₂, hb, hC₀, hθ, hδ, hloss, hmom, hev⟩ :=
    hComp σ M D hM hD hDM slack hslack A hd h0
  -- Choose an explicit `Negligible` envelope `errCal G`.
  let N_cal : ℕ := H₀.natDegree + 370
  let errCal : ℝ → ℝ := fun G =>
    totalLoss A k e D₁ D₂ G + G ^ N_cal * exp (-((log G) ^ 2 / 2)) + exp (-G) / 2
  have herr_neg : Negligible errCal := by
    have h1 := hloss
    have h2 := negligible_pow_mul_exp_neg_log_sq_div_two N_cal
    have h3 : Negligible (fun G : ℝ => exp (-G) / 2) := by
      intro A
      have h' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero A).div_const (2 : ℝ)
      rw [zero_div] at h'
      exact h'.congr (fun G => by ring)
    exact (h1.add h2).add h3
  refine ⟨b, R, C₀, θ, δ, H₀, D₁, D₂, errCal, hb, hC₀, hθ, hδ, herr_neg, hloss, hmom, ?_⟩
  have hlog_inf : Tendsto (fun l : ℕ => log (l : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let C_root : ℝ :=
    12 * (tree.denom : ℝ) * (2 : ℝ) ^ tree.height * 2 *
      ((tree.denom : ℝ) * ((D : ℝ) ^ (eK K)) * (2 * (b : ℝ))) +
    5 * (3 : ℝ) ^ tree.height +
    ((5 : ℝ) ^ tree.height) * √2 + 1
  have hC_root_pos : 0 < C_root := by positivity
  have hev_1 : ∀ᶠ l : ℕ in atTop, (1 : ℝ) ≤ (l : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with l hl; exact_mod_cast hl
  have hev_t2 : ∀ᶠ l : ℕ in atTop, (4 : ℝ) ≤ log (l : ℝ) :=
    hlog_inf.eventually (eventually_ge_atTop 4)
  have hev_η_small : ∀ᶠ l : ℕ in atTop,
      16 * ((tree.height : ℝ) + 2) ^ 2 * exp (-((log (l : ℝ)) ^ 4)) ≤ 1 := by
    have hlim : Tendsto (fun l : ℕ => exp (-((log (l : ℝ)) ^ 4))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hlog_inf))
    have hpos : (0 : ℝ) < (16 * ((tree.height : ℝ) + 2) ^ 2)⁻¹ := by positivity
    filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with l hl
    have := mul_le_mul_of_nonneg_left hl.le
      (by positivity : (0 : ℝ) ≤ 16 * ((tree.height : ℝ) + 2) ^ 2)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have hev_η_ε : ∀ᶠ l : ℕ in atTop,
      2 * (tree.height : ℝ) * exp (-((log (l : ℝ)) ^ 4)) ≤ exp (-((log (l : ℝ)) ^ 2)) := by
    have hlim : Tendsto (fun l : ℕ => exp ((log (l : ℝ)) ^ 2 - (log (l : ℝ)) ^ 4)) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hpos : Tendsto (fun l : ℕ => (log (l : ℝ)) ^ 4 - (log (l : ℝ)) ^ 2) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ hlog_inf
        filter_upwards [hlog_inf.eventually (eventually_ge_atTop (2 : ℝ))] with l hl
        have hsq : 4 ≤ (log (l : ℝ)) ^ 2 := by nlinarith
        have h4 : (log (l : ℝ)) ^ 4 = ((log (l : ℝ)) ^ 2) ^ 2 := by ring
        nlinarith
      exact (tendsto_neg_atTop_atBot.comp hpos).congr (fun l => by
        dsimp only [Function.comp_def]; ring)
    have hpos : (0 : ℝ) < (2 * (tree.height : ℝ) + 1)⁻¹ := by positivity
    filter_upwards [hlim.eventually (gt_mem_nhds hpos)] with l hl
    have hle : 2 * (tree.height : ℝ) * exp ((log (l : ℝ)) ^ 2 - (log (l : ℝ)) ^ 4) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hl.le
        (by positivity : (0 : ℝ) ≤ 2 * (tree.height : ℝ) + 1)
      rw [mul_inv_cancel₀ (by positivity)] at this
      nlinarith [exp_pos ((log (l : ℝ)) ^ 2 - (log (l : ℝ)) ^ 4)]
    have hmul := mul_le_mul_of_nonneg_right hle (exp_pos (-((log (l : ℝ)) ^ 2))).le
    rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
    convert hmul using 2
    ring
  have hev_H0 : ∀ᶠ l : ℕ in atTop, H₀.eval (l : ℝ) ≤ (l : ℝ) ^ (H₀.natDegree + 2) := by
    let S_H := ∑ i ∈ Finset.range (H₀.natDegree + 1), |H₀.coeff i|
    filter_upwards [eventually_ge_atTop (⌈S_H + 1⌉₊ + 1)] with l hl
    have hG1 : (1 : ℝ) ≤ (l : ℝ) := by
      have : 1 ≤ l := le_trans (Nat.le_add_left 1 _) hl
      exact_mod_cast this
    have hGS : S_H ≤ (l : ℝ) := by
      have h1 : S_H + 1 ≤ (⌈S_H + 1⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈S_H + 1⌉₊ : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) hl
      linarith
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ i ∈ Finset.range (H₀.natDegree + 1), H₀.coeff i * (l : ℝ) ^ i
        ≤ ∑ i ∈ Finset.range (H₀.natDegree + 1), |H₀.coeff i| * (l : ℝ) ^ H₀.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ H₀.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) i)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG1 hi') (abs_nonneg _))
      _ = S_H * (l : ℝ) ^ H₀.natDegree := by rw [← Finset.sum_mul]
      _ ≤ (l : ℝ) * (l : ℝ) ^ H₀.natDegree := mul_le_mul_of_nonneg_right hGS (pow_nonneg (by linarith) _)
      _ ≤ (l : ℝ) ^ 2 * (l : ℝ) ^ H₀.natDegree := by
          have : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
      _ = (l : ℝ) ^ (H₀.natDegree + 2) := by rw [pow_add, mul_comm]
  have hev_const : ∀ᶠ l : ℕ in atTop,
      (eK K : ℝ) * C_root ≤ (l : ℝ) ^ 10 := by
    filter_upwards [eventually_ge_atTop (⌈(eK K : ℝ) * C_root + 1⌉₊ + 1)] with l hl
    have hG1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hl
    have hle : (eK K : ℝ) * C_root ≤ (l : ℝ) := by
      have h1 : (eK K : ℝ) * C_root + 1 ≤ (⌈(eK K : ℝ) * C_root + 1⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(eK K : ℝ) * C_root + 1⌉₊ : ℝ) ≤ (l : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hl
      linarith
    exact hle.trans (le_self_pow₀ hG1 (by norm_num))
  filter_upwards [hev, hev_1, hev_t2, hev_η_small, hev_η_ε, hev_H0, hev_const] with
    l hl hG1 ht4 hηs hηε hH0 hC_bd
  obtain ⟨q, U, hRq, hMq, hlq_lo, hlq_hi, hPB, hall⟩ := hl
  let G := (l : ℝ)
  let t := log G
  let ε := exp (-(t ^ 2))
  let η := exp (-(t ^ 4))
  let m_batch : ℕ := ⌈exp (t ^ 2)⌉₊
  have hm_pos : 0 < m_batch := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨a, ha_q, ha_v0, ha_ε, ha_w90, ha_H0, ha_cmp⟩ := hall m_batch hm_pos
  have hη_pos : 0 < η := exp_pos _
  let ta := TreeAngle.ofSmall tree hη_pos hηs
  refine ⟨hη_pos, hηs, hηε, q, U, a, ta, hRq, hMq, hlq_lo, hlq_hi, hPB, ha_v0, ha_ε, ha_w90, ha_H0, ?_⟩
  intro shift hshift candidate symbol
  have hshift_ok : ∀ p, ShiftOK (G / 2) G ε (shift p) := by
    intro p
    obtain ⟨hleft, hright⟩ := abs_le.mp (hshift p)
    have hε_lt : 2 * ε < 1 := by
      have ht_sq : (2 : ℝ) ≤ t ^ 2 := by nlinarith
      have hexp : ε ≤ exp (-2) := exp_le_exp.mpr (by linarith)
      have he2 : (2 : ℝ) * exp (-2) < 1 := by
        have h3 : (2 : ℝ) < exp 2 := by
          have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
          linarith
        rw [Real.exp_neg]
        have hepos : 0 < exp 2 := exp_pos 2
        calc 2 * (exp 2)⁻¹ = 2 / exp 2 := by ring
          _ < 1 := (div_lt_one hepos).mpr h3
      linarith
    exact ⟨hright, by linarith only [hleft, hG1, hε_lt]⟩
  refine ⟨(ha_cmp ta shift hshift candidate symbol).2.2, ?_⟩
  intro Z _ _ r hr g₀ hg₀
  obtain ⟨rb, hrb_err, hcal⟩ := lem_C4_full_quantitative hPB (exp_pos _).le hM
    (Finset.subset_insert _ _) q.v.resPrime.property (Finset.mem_insert_self _ _) hRq
    a ta r (fun j => ha_H0 (r j) (hr j)) shift hshift_ok candidate symbol g₀ hg₀
  refine ⟨rb, hrb_err, fun P P_L u T_P hu0 huT hTH hPL hfac hdvd => ?_⟩
  obtain ⟨hlo, hhi⟩ := hcal P hu0 huT hTH hPL hfac hdvd
  have hsat_le :
      (∑ j : Z, T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η) / (Fintype.card Z : ℝ) ≤
        G ^ N_cal * exp (-(t ^ 2 / 2)) := by
    have hZ_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h2η : 2 * η ≤ 1 := by
      have : (4 : ℝ) ≤ ((tree.height : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith
    have htsq : (16 : ℝ) ≤ t ^ 2 := by
      have ht4' : (4 : ℝ) ≤ t := ht4
      nlinarith
    have ht4_ge : 2 * t ^ 2 ≤ t ^ 4 := by
      have htpow : t ^ 4 = (t ^ 2) ^ 2 := by ring
      nlinarith
    have hη_le_exp : η ≤ exp (-(t ^ 2 / 2)) := exp_le_exp.mpr (by linarith)
    have hη_mul_le : η * exp (t ^ 2) ≤ exp (-(t ^ 2 / 2)) := by
      rw [← Real.exp_add]
      exact exp_le_exp.mpr (by linarith)
    have haq_ge : exp (t ^ 2) ≤ (a.q : ℝ) := by
      rw [ha_q, Nat.cast_mul]
      have h1 : exp (t ^ 2) ≤ (m_batch : ℝ) := Nat.le_ceil _
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      nlinarith [exp_pos (t ^ 2)]
    have haq_le : (a.q : ℝ) ≤ 2 * (b : ℝ) * exp (t ^ 2) := by
      rw [ha_q, Nat.cast_mul]
      have hceil : (m_batch : ℝ) ≤ exp (t ^ 2) + 1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
      have hexp1 : (1 : ℝ) ≤ exp (t ^ 2) := one_le_exp (sq_nonneg t)
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      nlinarith
    have hsqrt_inv : (√(a.q : ℝ))⁻¹ ≤ exp (-(t ^ 2 / 2)) := by
      have hsq : exp (t ^ 2 / 2) ≤ √(a.q : ℝ) := by
        rw [Real.le_sqrt (exp_pos _).le (Nat.cast_nonneg _), ← Real.exp_nat_mul]
        have : (2 : ℕ) * (t ^ 2 / 2) = t ^ 2 := by push_cast; ring
        rw [this]
        exact haq_ge
      rw [Real.exp_neg]
      exact inv_anti₀ (exp_pos _) hsq
    have hterm_j (j : Z) :
        T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η ≤ G ^ N_cal * exp (-(t ^ 2 / 2)) := by
      have hsup_nat : Finset.univ.sup (a.rootLen (r j)) ≤
          (l ^ 100 + 1) * tree.denom * D ^ (eK K) * a.q := by
        refine Finset.sup_le fun w _ => ?_
        cases w with
        | none =>
          change a.S.dTot ≤ _
          have hd_le_q : a.S.dTot ≤ a.q := by have := a.S.len; omega
          have hfac1 : 1 ≤ (l ^ 100 + 1) * tree.denom * D ^ (eK K) :=
            Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) tree.denom_pos)
              (pow_pos (zero_lt_one.trans hD) _)
          calc a.S.dTot ≤ a.q := hd_le_q
            _ = 1 * a.q := (one_mul _).symm
            _ ≤ (l ^ 100 + 1) * tree.denom * D ^ (eK K) * a.q := Nat.mul_le_mul_right _ hfac1
        | some i =>
          change r j * tree.denom * a.L.m i * a.q ≤ _
          have hm_le_D : a.L.m i ≤ D ^ (eK K) := by
            have h2m : a.L.m i < 2 ^ (a.L.m i) := Nat.lt_two_pow_self
            have h2_le_card : 2 ≤ Fintype.card (a.L.k i) :=
              Nat.succ_le_of_lt (Fintype.one_lt_card (α := Res (a.L.v i)))
            have hpow_le : 2 ^ (a.L.m i) ≤ Fintype.card (a.L.k i) ^ (a.L.m i) :=
              Nat.pow_le_pow_left h2_le_card _
            have hsingle : Fintype.card (a.L.k i) ^ (a.L.m i) ≤
                ∏ i' : a.L.ι, Fintype.card (a.L.k i') ^ (a.L.m i') :=
              Finset.single_le_prod (f := fun i' : a.L.ι => Fintype.card (a.L.k i') ^ (a.L.m i'))
                (fun i' _ => Nat.one_le_pow _ _ Fintype.card_pos) (Finset.mem_univ i)
            rw [a.L.prod_card] at hsingle
            exact h2m.le.trans (hpow_le.trans hsingle)
          have hr_le : r j ≤ l ^ 100 + 1 := (hr j).trans (Nat.le_succ _)
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hr_le) hm_le_D)
      have hsup_real : ((Finset.univ.sup (a.rootLen (r j)) : ℕ) : ℝ) ≤
          2 * G ^ 100 * (tree.denom : ℝ) * ((D : ℝ) ^ (eK K)) * (2 * (b : ℝ) * exp (t ^ 2)) := by
        have hcast : ((Finset.univ.sup (a.rootLen (r j)) : ℕ) : ℝ) ≤
            ((l ^ 100 + 1 : ℕ) : ℝ) * (tree.denom : ℝ) * ((D : ℝ) ^ (eK K)) * (a.q : ℝ) := by
          exact_mod_cast hsup_nat
        have hl100 : ((l ^ 100 + 1 : ℕ) : ℝ) ≤ 2 * G ^ 100 := by
          push_cast
          have h1G : (1 : ℝ) ≤ G ^ 100 := one_le_pow₀ hG1
          linarith
        refine hcast.trans ?_
        have hstep1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl100 (Nat.cast_nonneg tree.denom))
            (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ (eK K))) (Nat.cast_nonneg a.q)
        exact hstep1.trans (mul_le_mul_of_nonneg_left haq_le (by positivity))
      have hraw_err_le : rawSatErr a (r j) η ≤ C_root * (2 * G ^ 100) * exp (-(t ^ 2 / 2)) := by
        unfold rawSatErr
        have hpow_bd := pow_one_add_sub_one_le (by positivity : (0 : ℝ) ≤ 2 * η) h2η tree.height
        have ht1 :
            12 * (tree.denom : ℝ) * ((Finset.univ.sup (a.rootLen (r j)) : ℕ) : ℝ) *
                ((1 + 2 * η) ^ tree.height - 1) ≤
            12 * (tree.denom : ℝ) * (2 : ℝ) ^ tree.height * 2 *
              ((tree.denom : ℝ) * ((D : ℝ) ^ (eK K)) * (2 * (b : ℝ))) *
              (2 * G ^ 100) * exp (-(t ^ 2 / 2)) := by
          have h1 : 12 * (tree.denom : ℝ) * ((Finset.univ.sup (a.rootLen (r j)) : ℕ) : ℝ) *
                ((1 + 2 * η) ^ tree.height - 1) ≤
              12 * (tree.denom : ℝ) *
                (2 * G ^ 100 * (tree.denom : ℝ) * ((D : ℝ) ^ (eK K)) * (2 * (b : ℝ) * exp (t ^ 2))) *
                ((2 : ℝ) ^ tree.height * (2 * η)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsup_real (by positivity)) hpow_bd
              (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by positivity)
          refine h1.trans ?_
          have hrew :
              12 * (tree.denom : ℝ) *
                (2 * G ^ 100 * (tree.denom : ℝ) * ((D : ℝ) ^ (eK K)) * (2 * (b : ℝ) * exp (t ^ 2))) *
                ((2 : ℝ) ^ tree.height * (2 * η)) =
              12 * (tree.denom : ℝ) * (2 : ℝ) ^ tree.height * 2 *
                ((tree.denom : ℝ) * ((D : ℝ) ^ (eK K)) * (2 * (b : ℝ))) *
                (2 * G ^ 100) * (η * exp (t ^ 2)) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hη_mul_le (by positivity)
        have h1_le_2G : (1 : ℝ) ≤ 2 * G ^ 100 := by
          have : (1 : ℝ) ≤ G ^ 100 := one_le_pow₀ hG1; linarith
        have ht2 : 5 * ((3 : ℝ) ^ tree.height - 1) * η ≤
            (5 * (3 : ℝ) ^ tree.height) * (2 * G ^ 100) * exp (-(t ^ 2 / 2)) := by
          have h3 : (3 : ℝ) ^ tree.height - 1 ≤ (3 : ℝ) ^ tree.height := by linarith
          calc 5 * ((3 : ℝ) ^ tree.height - 1) * η
              ≤ 5 * (3 : ℝ) ^ tree.height * exp (-(t ^ 2 / 2)) :=
                mul_le_mul (by linarith) hη_le_exp hη_pos.le (by positivity)
            _ = (5 * (3 : ℝ) ^ tree.height) * 1 * exp (-(t ^ 2 / 2)) := by ring
            _ ≤ (5 * (3 : ℝ) ^ tree.height) * (2 * G ^ 100) * exp (-(t ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1_le_2G (by positivity)) (exp_pos _).le
        have ht3 : ((5 : ℝ) ^ tree.height - 1) * √2 / √(a.q : ℝ) ≤
            ((5 : ℝ) ^ tree.height * √2) * (2 * G ^ 100) * exp (-(t ^ 2 / 2)) := by
          rw [div_eq_mul_inv]
          have h5 : ((5 : ℝ) ^ tree.height - 1) * √2 ≤ (5 : ℝ) ^ tree.height * √2 := by
            nlinarith [Real.sqrt_nonneg 2]
          calc ((5 : ℝ) ^ tree.height - 1) * √2 * (√(a.q : ℝ))⁻¹
              ≤ ((5 : ℝ) ^ tree.height * √2) * exp (-(t ^ 2 / 2)) :=
                mul_le_mul h5 hsqrt_inv (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
            _ = ((5 : ℝ) ^ tree.height * √2) * 1 * exp (-(t ^ 2 / 2)) := by ring
            _ ≤ ((5 : ℝ) ^ tree.height * √2) * (2 * G ^ 100) * exp (-(t ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1_le_2G (by positivity)) (exp_pos _).le
        dsimp only [C_root]
        have hpos_tail : 0 ≤ 1 * (2 * G ^ 100) * exp (-(t ^ 2 / 2)) := by positivity
        linarith only [ht1, ht2, ht3, hpos_tail]
      have hw_le : a.width (r j) ≤ G ^ (H₀.natDegree + 2) := by
        have hlog0 : 0 ≤ log (max 1 (a.C + a.B)) := log_nonneg (le_max_left _ _)
        linarith only [ha_H0 (r j) (hr j), hlog0, hH0]
      have hw_nn : 0 ≤ a.width (r j) := raw_width_nonneg a (r j)
      have hprod1 : T_P * (eK K : ℝ) * a.width (r j) ≤
          G ^ 250 * (eK K : ℝ) * G ^ (H₀.natDegree + 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hTH (Nat.cast_nonneg _)) hw_le hw_nn (by positivity)
      have hprod2 := mul_le_mul hprod1 hraw_err_le (rawSatErr_nonneg a (r j) hη_pos.le) (by positivity)
      refine hprod2.trans ?_
      have hrew :
          G ^ 250 * (eK K : ℝ) * G ^ (H₀.natDegree + 2) * (C_root * (2 * G ^ 100) * exp (-(t ^ 2 / 2))) =
          ((eK K : ℝ) * C_root) * 2 * G ^ (H₀.natDegree + 352) * exp (-(t ^ 2 / 2)) := by
        rw [show H₀.natDegree + 352 = 250 + (H₀.natDegree + 2) + 100 by omega, pow_add, pow_add]
        ring
      rw [hrew]
      have hG1' : (1 : ℝ) ≤ G := hG1
      have h2_le_G : (2 : ℝ) ≤ G := by
        have : (2 : ℝ) < exp 4 := by
          have := Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0); linarith
        have hG_ge : exp 4 ≤ G := by
          rw [← Real.exp_log (zero_lt_one.trans_le hG1')]
          exact exp_le_exp.mpr ht4
        linarith
      have hpow_cmp : ((eK K : ℝ) * C_root) * 2 * G ^ (H₀.natDegree + 352) ≤ G ^ N_cal := by
        have h1 : ((eK K : ℝ) * C_root) * 2 ≤ G ^ 10 * G :=
          mul_le_mul hC_bd h2_le_G (by norm_num) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith : 0 ≤ G) (H₀.natDegree + 352))
        refine h2.trans ?_
        have h3 : G ^ 10 * G * G ^ (H₀.natDegree + 352) = G ^ (H₀.natDegree + 363) := by
          calc G ^ 10 * G * G ^ (H₀.natDegree + 352)
              = G ^ 10 * G ^ 1 * G ^ (H₀.natDegree + 352) := by rw [pow_one]
            _ = G ^ (10 + 1 + (H₀.natDegree + 352)) := by rw [← pow_add, ← pow_add]
            _ = G ^ (H₀.natDegree + 363) := by congr 1; omega
        rw [h3]
        exact pow_le_pow_right₀ hG1' (by dsimp only [N_cal]; omega)
      exact mul_le_mul_of_nonneg_right hpow_cmp (exp_pos _).le
    rw [div_le_iff₀ hZ_pos]
    calc ∑ j : Z, T_P * (eK K : ℝ) * a.width (r j) * rawSatErr a (r j) η
        ≤ ∑ _j : Z, G ^ N_cal * exp (-(t ^ 2 / 2)) := Finset.sum_le_sum fun j _ => hterm_j j
      _ = G ^ N_cal * exp (-(t ^ 2 / 2)) * (Fintype.card Z : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hG0 : 0 ≤ G := zero_le_one.trans hG1
  have hloss_nn : 0 ≤ totalLoss A k e D₁ D₂ G := by
    unfold totalLoss Period.loss roundingError maxSteps; positivity
  have hcal_nn : 0 ≤ G ^ N_cal * exp (-(t ^ 2 / 2)) := by positivity
  dsimp only at hlo hhi ⊢
  rw [abs_le]
  dsimp only [errCal]
  constructor <;> linarith only [hlo, hhi, hsat_le, hloss_nn, hcal_nn]

end FullCalibration

/-! ## Section 4 · Marker tracking, jet supply on finished states (`thm:C(1)`), and nominal length -/

section FinishedMarkers

variable {F K Y : Type} [Fintype F] [Field K] [NumberField K]
    {k e L J M R : ℕ} {u₀ v₀ τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {A : F → ℕ → Finset Band} {g : F → 𝓞 K ≃+* 𝓞 K} {σ : Fin e ≃ Gal(K/ℚ)}
    {U : CorrectedAssembly A k L J bad g σ M R C₀ θ δ u₀ v₀ τ ξ W G ε}

/-- Predicate that a row `row` carries the marker `m` in its `old` list. -/
def RowHasMarker {X : Type} {E : Env X} (row : Row K X E) (m : Marker K) : Prop :=
  ∃ z : Fin row.n, row.old z = m

lemma rowHasMarker_updated_old {X : Type} {E : Env X} [Fintype Y]
    (R : Y → Row K X E) (N : Y → Row K (X × Digits R) (E.prod (tags R)))
    {y : Y} {m : Marker K} (h : RowHasMarker (R y) m) :
    RowHasMarker (updated R N y) m := by
  obtain ⟨z, hz⟩ := h
  refine ⟨Fintype.equivFin (R y).Occurrence (.inl z), ?_⟩
  simp only [updated_old, Row.flattened, Equiv.symm_apply_apply, Row.markerAt, hz]

lemma rowHasMarker_updated_new {X : Type} {E : Env X} [Fintype Y]
    (R : Y → Row K X E) (N : Y → Row K (X × Digits R) (E.prod (tags R)))
    {y : Y} (j : Fin (R y).k) {i : ℕ} (hi : i ∈ (R y).s j) :
    RowHasMarker (updated R N y) ⟨(R y).g j, (R y).D j i⟩ := by
  refine ⟨Fintype.equivFin (R y).Occurrence (.inr ⟨j, ⟨i, hi⟩⟩), ?_⟩
  simp only [updated_old, Row.flattened, Equiv.symm_apply_apply, Row.markerAt]

lemma rowHasMarker_result_old [Fintype Y] (r : CorrectedRoute U Y)
    (xs : List (RunKey F k e)) (a : MarkerState K Y) {y : Y} {m : Marker K}
    (h : RowHasMarker (a.R y) m) :
    RowHasMarker ((r.result xs a).R y) m := by
  induction xs generalizing a with
  | nil =>
    exact rowHasMarker_updated_old (r.prepare none a).R _ h
  | cons i xs ih =>
    exact ih (r.After a i) (rowHasMarker_updated_old (r.prepare (some i) a).R _ h)

lemma rowHasMarker_endAt_old [Fintype Y] (r : CorrectedRoute U Y)
    (a : MarkerState K Y) {y : Y} {m : Marker K} (h : RowHasMarker (a.R y) m) :
    RowHasMarker ((r.endAt a).R y) m :=
  rowHasMarker_result_old r r.order a h

lemma rowHasMarker_finishAt_old [Fintype Y] (rs : List (CorrectedRoute U Y))
    (a : MarkerState K Y) {y : Y} {m : Marker K} (h : RowHasMarker (a.R y) m) :
    RowHasMarker ((finishAt rs a).R y) m := by
  induction rs generalizing a with
  | nil => exact h
  | cons r rs ih => exact ih (r.endAt a) (rowHasMarker_endAt_old r a h)

/-- Every completion band installed by `r` at conjugate `j_e` appears in `(r.endAt a).R y`. -/
lemma rowHasMarker_endAt_completion [Fintype Y] (r : CorrectedRoute U Y)
    (a : MarkerState K Y) (y : Y) (j_e : Fin e)
    {tile : Tile e} (htile : tile ∈ (U.Z.P (r.source y j_e)).tiles e r.symbol.val) :
    RowHasMarker ((r.endAt a).R y)
      ⟨(runAut (σ j_e)).toRingHom,
        logBand (placedStart (U.Z.t (r.level, .inl r.candidate))
            (Schedule.start U.Z.P U.Z.t r.level (r.source y j_e)) tile + r.shift y)
          ((U.Z.P (r.source y j_e)).size r.symbol.val tile) ε⟩ := by
  suffices ∀ (xs : List (RunKey F k e)) (cur : MarkerState K Y),
      RowHasMarker ((r.result xs cur).R y)
        ⟨(runAut (σ j_e)).toRingHom,
          logBand (placedStart (U.Z.t (r.level, .inl r.candidate))
              (Schedule.start U.Z.P U.Z.t r.level (r.source y j_e)) tile + r.shift y)
            ((U.Z.P (r.source y j_e)).size r.symbol.val tile) ε⟩ from this r.order a
  intro xs
  induction xs with
  | nil =>
    intro cur
    let s_tiles := (U.Z.P (r.source y j_e)).tiles e r.symbol.val
    let idx_t : Fin s_tiles.card := s_tiles.equivFin ⟨tile, htile⟩
    have hi : idx_t.val ∈ ((r.prepare none cur).R y).s j_e := by
      change idx_t.val ∈ Finset.range ((U.Z.P (r.source y j_e)).tiles e r.symbol.val).card
      exact Finset.mem_range.mpr idx_t.isLt
    have hmk := rowHasMarker_updated_new (r.prepare none cur).R (Route.parked (r.prepare none cur)) j_e hi
    have hg_eq : ((r.prepare none cur).R y).g j_e = (runAut (σ j_e)).toRingHom := rfl
    have hD_eq : ((r.prepare none cur).R y).D j_e idx_t.val =
        logBand (placedStart (U.Z.t (r.level, .inl r.candidate))
            (Schedule.start U.Z.P U.Z.t r.level (r.source y j_e)) tile + r.shift y)
          ((U.Z.P (r.source y j_e)).size r.symbol.val tile) ε := by
      change (BandFamily.enc s_tiles (fun i =>
        logBand (placedStart (U.Z.t (r.level, .inl r.candidate))
            (Schedule.start U.Z.P U.Z.t r.level (r.source y j_e)) i + r.shift y)
          ((U.Z.P (r.source y j_e)).size r.symbol.val i) ε)).D idx_t.val = _
      simp only [BandFamily.enc, dite_eq_left idx_t.isLt, idx_t]
      rw [Equiv.symm_apply_apply]
    change RowHasMarker (updated (r.prepare none cur).R (Route.parked (r.prepare none cur)) y) _
    simpa only [hg_eq, hD_eq] using hmk
  | cons i xs ih =>
    intro cur
    exact ih (r.After cur i)

/-- Every singleton marker for `i ∈ r.order` on an active row `r.active i.1.1 y` appears in
`(r.endAt a).R y`. -/
lemma rowHasMarker_endAt_singleton [Fintype Y] (r : CorrectedRoute U Y)
    (a : MarkerState K Y) (y : Y) {i : RunKey F k e} (hi : i ∈ r.order)
    (hact : r.active i.1.1 y) :
    RowHasMarker ((r.endAt a).R y) ⟨(g i.1.1).toRingHom, r.single i⟩ := by
  suffices ∀ (xs : List (RunKey F k e)) (cur : MarkerState K Y), i ∈ xs →
      RowHasMarker ((r.result xs cur).R y) ⟨(g i.1.1).toRingHom, r.single i⟩ from
    this r.order a hi
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons j xs ih =>
    intro cur hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · refine rowHasMarker_result_old r xs (r.After cur i) ?_
      have hk : ((r.prepare (some i) cur).R y).k = 1 := by
        change (if r.active i.1.1 y then 1 else 0) = 1; exact ite_eq_left hact
      let j0 : Fin ((r.prepare (some i) cur).R y).k := ⟨0, by omega⟩
      have h0 : (0 : ℕ) ∈ ((r.prepare (some i) cur).R y).s j0 := by
        change (0 : ℕ) ∈ ({0} : Finset ℕ); exact Finset.mem_singleton_self 0
      have hmk := rowHasMarker_updated_new (r.prepare (some i) cur).R
        (Route.parked (r.prepare (some i) cur)) j0 h0
      have hg_eq : ((r.prepare (some i) cur).R y).g j0 = (g i.1.1).toRingHom := rfl
      have hD_eq : ((r.prepare (some i) cur).R y).D j0 0 = r.single i := rfl
      change RowHasMarker (updated (r.prepare (some i) cur).R (Route.parked (r.prepare (some i) cur)) y) _
      simpa only [hg_eq, hD_eq] using hmk
    · exact ih (r.After cur j) htail

/-- Pattern marker presence on `finishAt rs a` for any level `l` in `rs`, when
`shift p = log p.share`: the installed marker band equals
`enlargeBand ε hε ((D.scale (exp (U.Z.t (l, .inl (candidate l)) + θ))).scale p.share)`! -/
theorem finishAt_has_pattern_marker [Fintype Y]
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (leaf : Y → LeafPath tree) (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k + 1))
    (rs : List (CorrectedRoute U Y)) (a : MarkerState K Y)
    {l : Fin L} (hl : atLevel U leaf (fun p => log p.share) candidate symbol l ∈ rs)
    (y : Y) (j_e : Fin e) {D : Band} (hD : D ∈ A (leaf y, j_e) (symbol l).val) (hε : 0 ≤ ε) :
    let D_nom := D.scale (exp (U.Z.t (l, .inl (candidate l)) + θ)) (exp_pos _)
    RowHasMarker ((finishAt rs a).R y)
      ⟨(runAut (σ j_e)).toRingHom,
        enlargeBand ε hε (D_nom.scale (leaf y).share (by unfold LeafPath.share; positivity))⟩ := by
  intro D_nom
  induction rs generalizing a with
  | nil => cases hl
  | cons r rs ih =>
    rcases List.mem_cons.mp hl with hhead | htail
    · subst hhead
      refine rowHasMarker_finishAt_old rs
        ((atLevel U leaf (fun p => log p.share) candidate symbol l).endAt a) ?_
      have hle_k : (symbol l).val ≤ k := Nat.le_of_lt_succ (symbol l).isLt
      have hact := U.Z.actual (leaf y, j_e) (symbol l).val hle_k
      have hstart : θ + log D.lo ∈ ((U.Z.P (leaf y, j_e)).pat (symbol l).val).starts := by
        rw [hact.1]; exact Finset.mem_image_of_mem _ hD
      have htile : (Sum.inl (θ + log D.lo) : Tile e) ∈
          (U.Z.P (leaf y, j_e)).tiles e (symbol l).val :=
        Finset.inl_mem_disjSum.mpr hstart
      have hmk := rowHasMarker_endAt_completion
        (atLevel U leaf (fun p => log p.share) candidate symbol l) a y j_e htile
      have hband_eq :
          logBand (placedStart (U.Z.t (l, .inl (candidate l)))
              (Schedule.start U.Z.P U.Z.t l (leaf y, j_e)) (.inl (θ + log D.lo) : Tile e) +
              log (leaf y).share)
            ((U.Z.P (leaf y, j_e)).size (symbol l).val (.inl (θ + log D.lo) : Tile e)) ε =
          enlargeBand ε hε (D_nom.scale (leaf y).share (by unfold LeafPath.share; positivity)) := by
        have hlen_eq : ((U.Z.P (leaf y, j_e)).size (symbol l).val (.inl (θ + log D.lo) : Tile e)) = D.len :=
          hact.2.1 D hD
        have hsh_pos : 0 < (leaf y).share := by unfold LeafPath.share; positivity
        rw [hlen_eq]
        apply Band.ext
        · rw [logBand_lo _ (Band.len_pos D) hε]
          change exp (U.Z.t (l, .inl (candidate l)) + (θ + log D.lo) + log (leaf y).share - ε) =
            exp (-ε) * ((leaf y).share * (exp (U.Z.t (l, .inl (candidate l)) + θ) * D.lo))
          rw [show U.Z.t (l, .inl (candidate l)) + (θ + log D.lo) + log (leaf y).share - ε =
              (-ε) + (log (leaf y).share + ((U.Z.t (l, .inl (candidate l)) + θ) + log D.lo)) by ring,
            exp_add, exp_add, exp_add, exp_log hsh_pos, exp_log D.pos]
        · rw [logBand_hi _ (Band.len_pos D) hε, Band.len_eq]
          change exp (U.Z.t (l, .inl (candidate l)) + (θ + log D.lo) + log (leaf y).share +
              (log D.hi - log D.lo) + ε) =
            exp ε * ((leaf y).share * (exp (U.Z.t (l, .inl (candidate l)) + θ) * D.hi))
          rw [show U.Z.t (l, .inl (candidate l)) + (θ + log D.lo) + log (leaf y).share +
              (log D.hi - log D.lo) + ε =
              ε + (log (leaf y).share + ((U.Z.t (l, .inl (candidate l)) + θ) + log D.hi)) by ring,
            exp_add, exp_add, exp_add, exp_log hsh_pos, exp_log D.hi_pos]
      simpa only [atLevel, hband_eq] using hmk
    · exact ih (r.endAt a) htail

/-- **Unified filler marker presence on `finishAt rs a`**: for EVERY level `l` in `rs`, EVERY
filler `fi ∈ (U.Z.P (leaf y, j_e)).pieces e k` — whether completed (`groupNo fi ≤ symbol l`)
OR added as a singleton (`symbol l < groupNo fi`) — the EXACT SAME filler marker at slot
`U.Z.t (l, .inr ⟨(leaf y, j_e), ⟨fi, hfi⟩⟩)` (independent of `symbol l` and `candidate l`!)
appears in `(finishAt rs a).R y`! -/
theorem finishAt_has_filler_marker [Fintype Y]
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k + 1))
    (rs : List (CorrectedRoute U Y)) (a : MarkerState K Y)
    {l : Fin L} (hl : atLevel U leaf shift candidate symbol l ∈ rs)
    (y : Y) (j_e : Fin e) {fi : Filler e} (hfi : fi ∈ (U.Z.P (leaf y, j_e)).pieces e k) :
    RowHasMarker ((finishAt rs a).R y)
      ⟨(runAut (σ j_e)).toRingHom,
        logBand (U.Z.t (l, .inr ⟨(leaf y, j_e), ⟨fi, hfi⟩⟩) + shift (leaf y))
          ((U.Z.P (leaf y, j_e)).width fi) ε⟩ := by
  induction rs generalizing a with
  | nil => cases hl
  | cons r rs ih =>
    rcases List.mem_cons.mp hl with hhead | htail
    · subst hhead
      refine rowHasMarker_finishAt_old rs ((atLevel U leaf shift candidate symbol l).endAt a) ?_
      by_cases hmem : fi ∈ (U.Z.P (leaf y, j_e)).pieces e (symbol l).val
      · have htile : (Sum.inr fi : Tile e) ∈ (U.Z.P (leaf y, j_e)).tiles e (symbol l).val :=
          Finset.inr_mem_disjSum.mpr hmem
        have hmk := rowHasMarker_endAt_completion
          (atLevel U leaf shift candidate symbol l) a y j_e htile
        have hstart : Schedule.start U.Z.P U.Z.t l (leaf y, j_e) fi =
            U.Z.t (l, .inr ⟨(leaf y, j_e), ⟨fi, hfi⟩⟩) := dite_eq_left hfi
        simpa only [atLevel, placedStart, Sum.elim_inr, TilingPlan.size, hstart] using hmk
      · have hrem : fi ∈ remaining U.Z.P e (symbol l).val (leaf y, j_e) :=
          Finset.mem_sdiff.mpr ⟨hfi, hmem⟩
        obtain ⟨rp, rfl, hge, hlt⟩ := (mem_remaining (P := U.Z.P) (leaf y, j_e) fi).mp hrem
        let key : RunKey (LeafPath tree × Fin e) k e := (((leaf y, j_e), ⟨rp.1, hlt⟩), rp.2)
        have hkey_mem : key ∈ (atLevel U leaf shift candidate symbol l).order := by
          have hmem_s : key ∈ runSet (LeafPath tree × Fin e) k e
              (atLevel U leaf shift candidate symbol l).symbol.val :=
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩,
              Finset.mem_univ _⟩
          rw [← (atLevel U leaf shift candidate symbol l).order_set] at hmem_s
          exact List.mem_toFinset.mp (by convert hmem_s)
        have hact : (atLevel U leaf shift candidate symbol l).active key.1.1 y :=
          ⟨j_e, rfl⟩
        have hmk := rowHasMarker_endAt_singleton
          (atLevel U leaf shift candidate symbol l) a y hkey_mem hact
        have hlab : label U.Z.P key = ⟨(leaf y, j_e), ⟨.inr rp, hfi⟩⟩ := by
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          rfl
        have hband : (atLevel U leaf shift candidate symbol l).single key =
            logBand (U.Z.t (l, .inr ⟨(leaf y, j_e), ⟨.inr rp, hfi⟩⟩) + shift (leaf y))
              ((U.Z.P (leaf y, j_e)).width (.inr rp)) ε := by
          unfold CorrectedRoute.single singletonBand span
          rw [hlab]; rfl
        simpa only [hband] using hmk
    · exact ih (r.endAt a) htail

/-- Seeing `before a.R T_top` gives `L.RealizesProfile` for every marker in `(a.R y).old`. -/
lemma realizesProfile_of_before_marker [Profiles] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) [L.WindowLaws]
    (a : MarkerState K Y) [Fintype Y] {T_top : ℝ}
    {W : World L.series} {x : W.Val (fun _ => a.X)}
    (hsee : W.Sees ((before a.R T_top).read L) x)
    {y : Y} {m : Marker K} (hmk : RowHasMarker (a.R y) m) :
    L.RealizesProfile W (.full (a.R y).I) (rise 0 T_top (m.D : Set ℝ))
      (fun i w => m.g ((a.R y).z (x i w))) := by
  obtain ⟨z, hz⟩ := hmk
  unfold before Row.original stack at hsee
  rw [Test.read_sum, World.sees_finset_sup] at hsee
  have hy := hsee.2 y (Finset.mem_univ y)
  rw [Test.read_sum, World.sees_finset_sup] at hy
  have hz' := hy.2 z (Finset.mem_univ z)
  rw [hz] at hz'
  exact (Period.sees.mp hz').2

/-- **Marker jet supply on any finished state (`thm:C(1)`)**:
whenever every marked leaf `p` (`marked p = true`) and every scalar coordinate `d : Fin a.q`
of packet `j₀` carries the marker `⟨(runAut τ⁻¹).toRingHom, enlargeBand ε hε (D.scale (p.share * freq v κ m))⟩`
in `x'.R (idx j₀ p d)`, seeing `before x'.R T_top` together with `rb.C.read L.series 1` supplies
the jet of index `(m, emb v τ)` and order `∑ p, if marked p then 1 else 0` on `D` at height
`T_top / 3 ^ tree.height` for every coordinate `k : Fin a.q` of `rb.out`! -/
theorem lem_C1_marker_finished [Profiles] [Fintype Y] {Z : Type} [Fintype Z]
    {tree : GateTree} {D_step : ℕ} {η : ℝ} {I : Sector}
    (a : TreeAlphabet K tree D_step) (ta : TreeAngle tree η I)
    {H : ℝ} (x' : MarkerState K Y) (idx : Z → LeafPath tree → Fin a.q → Y)
    (hsec : ∀ j p d, (x'.R (idx j p d)).I = ta.leafSec p)
    (rb : Original x'.R a.δ ta idx (fun _ => a.S.M) H)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws]
    {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b}
    (hReady : Ready T) {m : ℕ} (hm : m ≤ b.shifts) (τ : Gal(K/ℚ))
    (W : World L.series) (z : W.Val (fun _ => x'.X × rb.U))
    {T_top : ℝ} (hsee_bef : W.Sees ((before x'.R T_top).read L) (fun i w => (z i w).1))
    (hsee_ch : W.Sees (rb.C.read L.series 1) z)
    (j₀ : Z) (marked : LeafPath tree → Bool)
    (hord : 2 * (∑ p : LeafPath tree, if marked p then 1 else 0) ≤ b.n)
    (D : Band) {ε : ℝ} (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    (hT0 : 0 ≤ T_top) (hTH : T_top / 3 ^ tree.height ≤ H) (hen : D.hi * T_top ≤ b.energy)
    (hmk : ∀ p, marked p = true → ∀ d : Fin a.q,
      RowHasMarker (x'.R (idx j₀ p d))
        ⟨(runAut τ⁻¹).toRingHom,
          enlargeBand ε (le_trans (by have := ta.η_pos; positivity) hε_tree)
            (D.scale (p.share * freq v κ m)
              (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos)))⟩) :
    ∀ k : Fin a.q,
      W.Has (T.jet I (m, emb v τ) (∑ p : LeafPath tree, if marked p then 1 else 0)
        (Strip.rect b D (T_top / 3 ^ tree.height))).raw
        (T.push W (fun i w => rb.out (z i w) (j₀, k))) := by
  have hη_pos : 0 < η := ta.η_pos
  have hη_small : η ≤ 1 / 10 := ta.η_small
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε_tree
  let D_leaf (p : LeafPath tree) : Band :=
    enlargeBand ε hε0 (D.scale (p.share * freq v κ m)
      (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos)))
  let f_prof (p : LeafPath tree) : ℝ → ℝ := rise 0 T_top (D_leaf p : Set ℝ)
  have hch_j0 := (rb.projects j₀).2 L.series 1 W z hsee_ch
  exact lem_C1_marker
    (input_typed a.δ x'.R (idx j₀) a.S.M ta (hsec j₀))
    (rb.packet j₀).realizes hReady hm τ zero_le_one W
    (fun i w => ((z i w).1, rb.proj j₀ (z i w).2)) hch_j0
    hη_pos hη_small marked hord D hε_tree hT0 (by simpa only [one_mul] using hTH) hen
    f_prof
    (fun p _ => (D_leaf p).window_up 0 T_top)
    (fun p _ r hr => by
      dsimp only [f_prof, rise]
      have hr' : r ∈ (D_leaf p : Set ℝ) := hr
      rw [ite_eq_left hr']
      exact le_max_right _ _)
    (fun p hp k => by
      have hrad : Profile.Radial 0 (f_prof p) := ((D_leaf p).window_up 0 T_top).toRadial
      have hterm (d : Fin a.q) :
          L.RealizesProfile W (.full (ta.leafSec p)) (f_prof p)
            ((runAut τ⁻¹ (a.S.M p k d)) •
              fun i w => runAut τ⁻¹ ((x'.R (idx j₀ p d)).z (z i w).1)) := by
        have hr0 := realizesProfile_of_before_marker L x' hsee_bef (hmk p hp d)
        rw [hsec j₀ p d] at hr0
        exact hr0.smul hrad (runAut τ⁻¹ (a.S.M p k d))
      have hsum := ScaledModel.RealizesProfile.sum (s := Finset.univ)
        (fun d _ => hterm d)
      refine hsum.congr (.of_forall fun i => funext fun w => ?_)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, input, Matrix.mulVec, dotProduct]
      change ∑ d : Fin a.q, (runAut τ⁻¹) (a.S.M p k d) *
          (runAut τ⁻¹) ((x'.R (idx j₀ p d)).z (z i w).1) =
        τ⁻¹ • ∑ d : Fin a.q, a.S.M p k d * (x'.R (idx j₀ p d)).z (z i w).1
      rw [smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (runAut τ⁻¹) (a.S.M p k d) * (runAut τ⁻¹) ((x'.R (idx j₀ p d)).z (z i w).1) =
        (runAut τ⁻¹) (a.S.M p k d * (x'.R (idx j₀ p d)).z (z i w).1)
      rw [map_mul])

/-- Primed-output corollary of `lem_C1_marker_finished` (`thm:C(1)` for any `𝓞 K`-linear
combination of packets via `TreeShadow.lem_C1_marker_primed`). -/
theorem lem_C1_marker_finished_primed [Profiles] [Fintype Y] {Z : Type} [Fintype Z]
    {tree : GateTree} {D_step : ℕ} {η : ℝ} {I : Sector}
    (a : TreeAlphabet K tree D_step) (ta : TreeAngle tree η I)
    {H : ℝ} (x' : MarkerState K Y) (idx : Z → LeafPath tree → Fin a.q → Y)
    (hsec : ∀ j p d, (x'.R (idx j p d)).I = ta.leafSec p)
    (rb : Original x'.R a.δ ta idx (fun _ => a.S.M) H)
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} [L.WindowLaws]
    {P : Prism v.resPrime K} {b : Budget v.resPrime} {T : Frame L.series P b}
    (hReady : Ready T) {m : ℕ} (hm : m ≤ b.shifts) (τ : Gal(K/ℚ))
    (W : World L.series) (z : W.Val (fun _ => x'.X × rb.U))
    {T_top : ℝ} (hsee_bef : W.Sees ((before x'.R T_top).read L) (fun i w => (z i w).1))
    (hsee_ch : W.Sees (rb.C.read L.series 1) z)
    (s : Finset Z) (c : Z → 𝓞 K) (marked : LeafPath tree → Bool)
    (hord : 2 * (∑ p : LeafPath tree, if marked p then 1 else 0) ≤ b.n)
    (D : Band) {ε : ℝ} (hε_tree : 2 * (tree.height : ℝ) * η ≤ ε)
    (hT0 : 0 ≤ T_top) (hTH : T_top / 3 ^ tree.height ≤ H) (hen : D.hi * T_top ≤ b.energy)
    (hmk : ∀ j ∈ s, ∀ p, marked p = true → ∀ d : Fin a.q,
      RowHasMarker (x'.R (idx j p d))
        ⟨(runAut τ⁻¹).toRingHom,
          enlargeBand ε (le_trans (by have := ta.η_pos; positivity) hε_tree)
            (D.scale (p.share * freq v κ m)
              (mul_pos (by unfold LeafPath.share; positivity) (freq_pos hReady.pos)))⟩)
    (k : Fin a.q) :
    W.Has (T.jet I (m, emb v τ) (∑ p : LeafPath tree, if marked p then 1 else 0)
      (Strip.rect b D (T_top / 3 ^ tree.height))).raw
      (T.push W (fun i w => ∑ j ∈ s, c j * rb.out (z i w) (j, k))) :=
  lem_C1_marker_primed T s c (fun j i w k' => rb.out (z i w) (j, k'))
    (fun j hj => lem_C1_marker_finished a ta x' idx hsec rb hReady hm τ W z hsee_bef hsee_ch
      j marked hord D hε_tree hT0 hTH hen (hmk j hj)) k

/-- **Exact one-level nominal length decomposition**:
the sum of completion tiles and remaining singletons on leaf `p` at symbol `s` equals
a constant filler length `∑ j_e, (U.Z.P (p, j_e)).free k` (independent of `s`, `l`, `candidate`!)
plus the prescribed pattern log-length `∑ j_e, ∑ D ∈ A (p, j_e) s.val, D.len`! -/
theorem nominalLength_one_level_decomp
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (s : Fin (k + 1)) (p : LeafPath tree) :
    nominalTiles U s p + nominalSingletons U s p =
      (∑ j_e : Fin e, (U.Z.P (p, j_e)).free k) +
        ∑ j_e : Fin e, ∑ D ∈ A (p, j_e) s.val, D.len := by
  have he : 0 < e := U.Z.placed.degree
  have hs : s.val ≤ k := Nat.le_of_lt_succ s.isLt
  have htiles : nominalTiles U s p =
      (∑ j_e : Fin e, (U.Z.P (p, j_e)).free s.val) +
        ∑ j_e : Fin e, ∑ D ∈ A (p, j_e) s.val, D.len := by
    unfold nominalTiles
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j_e _ => ?_
    rw [(U.Z.P (p, j_e)).total he s.val, (U.Z.P (p, j_e)).period_eq s.val,
      (U.Z.actual (p, j_e) s.val hs).2.2.2]
  have hsing : nominalSingletons U s p =
      ∑ j_e : Fin e, ((U.Z.P (p, j_e)).free k - (U.Z.P (p, j_e)).free s.val) := by
    rw [nominalSingletons_eq, CorrectedAssembly.pairs, Finset.sum_product,
      Fintype.sum_prod_type]
    have hmul_in :
        (e : ℝ) * ∑ x : LeafPath tree, ∑ y : Fin e,
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => s.val ≤ i.val),
              (if p = x then runWidth (U.Z.P (x, y)).free e i.val else 0) =
        ∑ x : LeafPath tree, ∑ y : Fin e,
            (e : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin k => s.val ≤ i.val),
              (if p = x then runWidth (U.Z.P (x, y)).free e i.val else 0) := by
      simp_rw [Finset.mul_sum]
    rw [hmul_in]
    have hcollapse :
        ∑ x : LeafPath tree, ∑ y : Fin e,
          (e : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin k => s.val ≤ i.val),
            (if p = x then runWidth (U.Z.P (x, y)).free e i.val else 0) =
        ∑ y : Fin e,
          (e : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin k => s.val ≤ i.val),
            runWidth (U.Z.P (p, y)).free e i.val := by
      have hite (x : LeafPath tree) :
          ∑ y : Fin e, (e : ℝ) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin k => s.val ≤ i.val),
                (if p = x then runWidth (U.Z.P (x, y)).free e i.val else 0) =
            if x = p then
              ∑ y : Fin e, (e : ℝ) *
                ∑ i ∈ Finset.univ.filter (fun i : Fin k => s.val ≤ i.val),
                  runWidth (U.Z.P (p, y)).free e i.val
            else 0 := by
        by_cases hxp : x = p
        · subst hxp; simp
        · have hne : p ≠ x := Ne.symm hxp
          simp [hxp, hne]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hcollapse]
    refine Finset.sum_congr rfl fun j_e _ => ?_
    have he_ne : (e : ℝ) ≠ 0 := by positivity
    have hterm (g_idx : Fin k) :
        (e : ℝ) * runWidth (U.Z.P (p, j_e)).free e g_idx.val =
          (U.Z.P (p, j_e)).free (g_idx.val + 1) - (U.Z.P (p, j_e)).free g_idx.val := by
      unfold runWidth; exact mul_div_cancel₀ _ he_ne
    rw [Finset.mul_sum]
    simp_rw [hterm]
    have hico :
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => s.val ≤ i.val),
            ((U.Z.P (p, j_e)).free (i.val + 1) - (U.Z.P (p, j_e)).free i.val) =
        ∑ m ∈ Finset.Ico s.val k, ((U.Z.P (p, j_e)).free (m + 1) - (U.Z.P (p, j_e)).free m) := by
      refine Finset.sum_nbij (fun i : Fin k => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
        exact ⟨⟨m, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hico]
    have htelesc (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
        ∑ m ∈ Finset.Ico a b, (f (m + 1) - f m) = f b - f a := by
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hab ih =>
        rw [Finset.sum_Ico_succ_top hab, ih]
        ring
    exact htelesc (U.Z.P (p, j_e)).free s.val k hs
  rw [htiles, hsing, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j_e _ => by ring

/-- Exact total nominal filler log-length on leaf `p` across one level (`= ∑ j_e, (U.Z.P (p, j_e)).free k`). -/
def oneLevelFillerLength {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (p : LeafPath tree) : ℝ :=
  ∑ j_e : Fin e, (U.Z.P (p, j_e)).free k

/-- Exact nominal length decomposition over all `L` levels. -/
theorem nominalLength_decomp
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u₀ v₀ τ ξ W G ε)
    (symbol : Fin L → Fin (k + 1)) (p : LeafPath tree) :
    nominalLength U symbol p =
      (L : ℝ) * oneLevelFillerLength U p +
        ∑ l : Fin L, ∑ j_e : Fin e, ∑ D ∈ A (p, j_e) (symbol l).val, D.len := by
  unfold nominalLength oneLevelFillerLength
  simp_rw [nominalLength_one_level_decomp U (symbol _) p, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end FinishedMarkers

end TwoBand.Calibration.FullCalibration
