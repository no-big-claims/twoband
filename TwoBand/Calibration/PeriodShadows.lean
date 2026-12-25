import TwoBand.Calibration.PeriodCost

/-!
Comparison in two different auxiliary environments, §7.4.
Pull the old shadow chain back along the projection forgetting all
digits. A permutation makes the cost of the old list with the digit
taps exactly additive, even after subtracting the old background.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period
open Real NumberField Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators Classical
open OAI.NumberTheory.Beal.Width

variable {X Y U V : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    [Finite U] [Nonempty U] [Finite V] [Nonempty V]
    {A : Env X} {B : Env Y} {E : Env U} {G : Env V}

section Background
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

private def rotate : (X × Y) × U ≃ (X × U) × Y where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite U] [Nonempty U] in
private theorem rotate_iso :
    ((A.prod B).prod E).IsIso ((A.prod E).prod B) rotate :=
  fun _ _ _ => ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

private theorem rotate_cost (r : Read L (fun _ => A.prod E)) (d : Read L (fun _ => B)) :
    ((r.comap (fun _ z => (z.1.1,z.2)) ⊔ d.comap (fun _ z => z.1.2)) :
      Read L (fun _ => (A.prod B).prod E)).cost = r.cost + d.cost := by
  let e := rotate (X := X) (Y := Y) (U := U)
  have he : ((A.prod B).prod E).IsIso ((A.prod E).prod B) e := rotate_iso
  rw [← Read.cost_prod, ← Read.cost_comap (.of_forall fun _ => he)]
  unfold Read.left Read.right
  rw [Read.comap_sup (.of_forall fun _ => he.local),
    Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => he.local),
    Read.comap_comap (.of_forall fun _ => Env.local_snd) (.of_forall fun _ => he.local)]
  rfl

/-- Two arbitrary shadow chains. Only the new chain has access to
the new alphabet. The cost of the digit probe is paid in full. -/
theorem shadow_compare (c : ShadowChain A U E) (c' : ShadowChain (A.prod B) V G)
    {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (r : Read L (fun _ => A.prod E)) (d : Read L (fun _ => B))
    (q : Read L (fun _ => (A.prod B).prod G))
    (hr : ∀ (W : World L) (x : W.Val (fun _ => (X × Y) × (U × V))),
      W.Sees (c.read L s) (fun i w => ((x i w).1.1,(x i w).2.1)) →
      W.Sees (c'.read L s') (fun i w => ((x i w).1,(x i w).2.2)) →
      W.Sees q (fun i w => ((x i w).1,(x i w).2.2)) →
      W.Sees r (fun i w => ((x i w).1.1,(x i w).2.1)) ∧
        W.Sees d (fun i w => (x i w).1.2)) :
    (r ⊔ c.read L s).cost + d.cost - (c.read L s).cost ≤
      (q ⊔ c'.read L s').cost - (c'.read L s').cost +
        Asymptotic.const u (s * c.err + s' * c'.err) := by
  let f : (X × Y) × U → X × U := fun z => (z.1.1,z.2)
  let g : (X × Y) × U → Y := fun z => z.1.2
  have hf : ((A.prod B).prod E).Local (A.prod E) f := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : ((A.prod B).prod E).Local B g := fun _ _ _ h => h.1.2
  let a : Read L (fun _ => (A.prod B).prod E) :=
    r.comap (fun _ => f) ⊔ d.comap (fun _ => g)
  have hh := ShadowChain.diamond_cost_le₂ L hs hs' (c.pullback Env.local_fst) c' a q
    (by
      intro W x h₁ h₂ hq
      rw [ShadowChain.pullback_read] at h₁
      obtain ⟨ho,hd⟩ := hr W x ((World.sees_comap (.of_forall fun _ => hf)).mp h₁).2 h₂ hq
      exact World.sees_sup.mpr ⟨(World.sees_comap (.of_forall fun _ => hf)).mpr
        ⟨h₁.assigns,ho⟩,(World.sees_comap (.of_forall fun _ => hg)).mpr ⟨h₁.assigns,hd⟩⟩)
  rw [ShadowChain.pullback_read,ShadowChain.pullback_err] at hh
  have hbg : ((c.read L s).comap (fun _ => f) : Read L (fun _ => (A.prod B).prod E)).cost =
      (c.read L s).cost := by
    have h := rotate_cost (c.read L s) (⊥ : Read L (fun _ => B))
    rw [Read.comap_bot (.of_forall fun _ => hg), sup_bot_eq, Read.cost_bot, add_zero] at h
    exact h
  have hsum : (a ⊔ (c.read L s).comap (fun _ => f)).cost =
      (r ⊔ c.read L s).cost + d.cost := by
    unfold a
    rw [sup_right_comm, ← Read.comap_sup (.of_forall fun _ => hf)]
    exact rotate_cost _ _
  rw [← hsum, ← hbg]
  exact hh

end Background
section Prices
variable {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ T M : ℝ} {F : Type} [Fintype F]
    (R : F → Row K X A) {L : ScaledModel v κ} [L.WindowLaws]

/-- Supply of the old output, given both shadows and the new digits.
There is no cost bound among these hypotheses. -/
def Sends (c : ShadowChain A U E) (c' : ShadowChain (A.prod (tags R)) V G)
    (s s' T : ℝ) (t : Read L.series (fun _ => A.prod E))
    (q : Read L.series (fun _ => (A.prod (tags R)).prod G)) : Prop :=
  ∀ (W : World L.series) (x : W.Val (fun _ => (X × Digits R) × (U × V))),
    W.Sees (c.read L.series s) (fun i w => ((x i w).1.1,(x i w).2.1)) →
    W.Sees (c'.read L.series s') (fun i w => ((x i w).1,(x i w).2.2)) →
    W.Sees q (fun i w => ((x i w).1,(x i w).2.2)) →
    (∀ l, W.Has (Probe.tap (up T) : Probe L.series (R l).I _)
      (fun i w => (x i w).1.2 l : W.Val (fun _ => (R l).Digit))) →
    W.Sees t (fun i w => ((x i w).1.1,(x i w).2.1))

set_option maxHeartbeats 850000 in
/-- The input rows can be correlated. Only the digits are independent.
A joint output test incurs a single restoration charge. -/
theorem warm_shadows_supported {p : ℕ}
    (hunit : ∃ N : ℕ, Nat.Coprime N v.resPrime.val ∧ p = v.resPrime.val * N)
    (hM : 0 < M) (hT : 0 ≤ T) (hg : ∀ l, (R l).Good v κ T M p)
    (he : v.e = 1) (hf : v.f = 1)
    {c : ShadowChain A U E} {c' : ShadowChain (A.prod (tags R)) V G}
    {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    {t : Read L.series (fun _ => A.prod E)}
    {q : Read L.series (fun _ => (A.prod (tags R)).prod G)}
    (hr : Sends R (L := L) c c' s s' T t q) :
    (((before R T).read L).left (fun _ => E) ⊔ t ⊔ c.read L.series s).cost +
        Asymptotic.const L.U (capacity R T) - (c.read L.series s).cost ≤
      (((afterStep R T).read L).left (fun _ => G) ⊔ q ⊔ c'.read L.series s').cost -
        (c'.read L.series s').cost +
        Asymptotic.const L.U (s * c.err + s' * c'.err +
          restoration R (κ * log (v.resPrime.val : ℝ) / M)) := by
  let r := κ * log (v.resPrime.val : ℝ) / M
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg L.nonneg
    (log_nonneg (by exact_mod_cast v.resPrime.property.one_lt.le))) hM.le
  let d : Read L.series (fun _ => tags R) := Read.tap (up T) (fun _ => id)
  have hd : d.cost = Asymptotic.const L.U (capacity R T) := by
    unfold d
    rw [tags, Read.cost_tap_id_pi (A := fun l _ => Env.atom (R l).I (R l).Digit),
      capacity, map_sum]
    exact Finset.sum_congr rfl fun _ _ => Read.cost_tap_id_atom_up hT
  have hj := shadow_compare c c' hs hs'
    (((before R (T-r)).read L).left (fun _ => E) ⊔ t) d
    (((afterStep R T).read L).left (fun _ => G) ⊔ q) (by
      intro W x h₁ h₂ hq
      obtain ⟨hb,ho⟩ := World.sees_sup.mp hq
      have hh := ((World.sees_comap (.of_forall fun _ => Env.local_fst)).mp hb).2
      rw [afterStep,Test.read_sum,World.sees_finset_sup] at hh
      have hd' (l : F) := (R l).recover_supported hunit hM (hg l) he hf (hh.2 l (Finset.mem_univ _))
      refine ⟨World.sees_sup.mpr ⟨?_,hr W x h₁ h₂ ho fun l => (hd' l).2⟩,?_⟩
      · apply (World.sees_comap (.of_forall fun _ => Env.local_fst)).mpr
        refine ⟨h₁.assigns,?_⟩
        rw [before, Test.read_sum, World.sees_finset_sup]
        exact ⟨hh.1.map (f := fun _ => Prod.fst) (.of_forall fun _ => Env.local_fst),fun l _ => (hd' l).1⟩
      · exact World.sees_tap.mpr ⟨hh.1.map (f := fun _ => Prod.snd) (.of_forall fun _ => Env.local_snd),
          World.at_pi.mpr fun l => (World.has_tap.mp (hd' l).2).2⟩)
  have hu : ((before R T).read L).UB ((before R (T-r)).read L)
      (Asymptotic.const L.U (restoration R r)) := by
    rw [before,before,Test.read_sum,Test.read_sum,restoration,map_sum]
    exact Read.ub_finset_sup fun j _ => trim_ub L (R j).typed (R j).old hr0
  have hh := (((hu.comap (.of_forall fun _ => Env.local_fst)).sup_right t).sup_right
    (c.read L.series s)).cost
  rw [← hd, map_add, ← add_assoc]
  refine le_trans ?_ (add_le_add hj (le_refl _))
  rw [sub_add_eq_add_sub, add_right_comm _ d.cost]
  exact sub_le_sub (add_le_add hh le_rfl) le_rfl

theorem warm_shadows (hM : 0 < M) (hT : 0 ≤ T) (hg : ∀ l, (R l).Good v κ T M)
    (he : v.e = 1) (hf : v.f = 1)
    {c : ShadowChain A U E} {c' : ShadowChain (A.prod (tags R)) V G}
    {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    {t : Read L.series (fun _ => A.prod E)}
    {q : Read L.series (fun _ => (A.prod (tags R)).prod G)}
    (hr : Sends R (L := L) c c' s s' T t q) :
    (((before R T).read L).left (fun _ => E) ⊔ t ⊔ c.read L.series s).cost +
        Asymptotic.const L.U (capacity R T) - (c.read L.series s).cost ≤
      (((afterStep R T).read L).left (fun _ => G) ⊔ q ⊔ c'.read L.series s').cost -
        (c'.read L.series s').cost +
        Asymptotic.const L.U (s * c.err + s' * c'.err +
          restoration R (κ * log (v.resPrime.val : ℝ) / M)) :=
  warm_shadows_supported R ⟨1,Nat.coprime_one_left _, (Nat.mul_one _).symm⟩ hM hT hg he hf hs hs' hr

end Prices

end TwoBand.Calibration.Period
