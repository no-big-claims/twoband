import TwoBand.Calibration.PeriodTree

/-!
Parallel period comparison. Different packets use different leaf rows
and matrices. A linear tap may mix coordinates of every packet. We
allocate the allowed shadow error before choosing the output tests.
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

variable {X J : Type} [Finite X] [Nonempty X] {A : Env X}

section Products

variable {U V : Type} [Finite U] [Nonempty U] [Finite V] [Nonempty V]
    {E : Env U} {G : Env V} {Z : J → Type} [∀ j, Finite (Z j)] [∀ j, Nonempty (Z j)]
    {B : ∀ j, Env (Z j)}

def Projects (C : ShadowChain A U E) (D : ShadowChain A V G) (f : U → V) : Prop :=
  E.Local G f ∧ ∀ {ι : Type} {u : Ultrafilter ι} (L : Series u) (s : ℝ)
    (W : World L) (x : W.Val (fun _ => X × U)), W.Sees (C.read L s) x →
    W.Sees (D.read L s) (fun i w => ((x i w).1,f (x i w).2))

theorem combine (C : ∀ j, ShadowChain A (Z j) (B j)) (t : Finset J) :
    ∃ (U : Type) (_ : Finite U) (_ : Nonempty U) (E : Env U) (D : ShadowChain A U E),
      D.err = ∑ j ∈ t, (C j).err ∧ ∀ j ∈ t, ∃ f, Projects D (C j) f := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,inferInstance,_,ShadowChain.nil,
      by simp [ShadowChain.err],by simp⟩
  | @insert j t hj ih =>
    obtain ⟨V,hV,nV,E,D,herr,hD⟩ := ih
    obtain ⟨U,hU,nU,G,Q,e,_,he,hi,hr⟩ := (C j).exists_prod D
    refine ⟨U,hU,nU,G,Q,by rw [he,herr,Finset.sum_insert hj],?_⟩
    have h₁ : (A.prod G).Local (A.prod (B j)) (fun z => (z.1,(e z.2).1)) :=
      fun _ _ _ h => ⟨h.1,(hi.local h.2).1⟩
    have h₂ : (A.prod G).Local (A.prod E) (fun z => (z.1,(e z.2).2)) :=
      fun _ _ _ h => ⟨h.1,(hi.local h.2).2⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · refine ⟨fun z => (e z).1,fun _ _ _ h => (hi.local h).1,?_⟩
      intro ι u L s W x hx
      rw [hr,World.sees_sup] at hx
      exact ((World.sees_comap (.of_forall fun _ => h₁)).mp hx.1).2
    · obtain ⟨f,hf,hp⟩ := hD k hk
      refine ⟨fun z => f (e z).2,fun _ _ _ h => hf (hi.local h).2,?_⟩
      intro ι u L s W x hx
      rw [hr,World.sees_sup] at hx
      exact hp L s W _ (((World.sees_comap (.of_forall fun _ => h₂)).mp hx.2).2)

end Products

variable {K : Type} [Field K] [NumberField K]
    {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {x : J → LeafPath t → X → BatchRing K q δ}

structure Family (A : Env X) (δ : 𝓞 K) (ta : TreeAngle t η I)
    (H : ℝ) (x : J → LeafPath t → X → BatchRing K q δ) where
  packet : ∀ j, Run A δ ta H (x j)
  U : Type
  [finite : Finite U]
  [nonempty : Nonempty U]
  E : Env U
  C : ShadowChain A U E
  proj : ∀ j, U → (packet j).U
  projects : ∀ j, Projects C (packet j).C (proj j)

attribute [instance] Family.finite Family.nonempty

theorem family_exists [Fintype J] (hx : ∀ j l, A.Typed (ta.leafSec l) (x j l)) (hH : 0 ≤ H)
    {ε : ℝ} (hε : 0 < ε) : ∃ r : Family A δ ta H x, r.C.err ≤ ε := by
  let a := (Fintype.card J : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  choose r hr using fun j => run_exists (ta := ta) (hx j) hH (div_pos hε ha)
  obtain ⟨U,hU,nU,E,D,herr,hD⟩ := combine (fun j => (r j).C) Finset.univ
  choose f hf using fun j => hD j (Finset.mem_univ _)
  refine ⟨⟨r,U,E,D,f,hf⟩,?_⟩
  change D.err ≤ ε
  rw [herr]
  refine (Finset.sum_le_sum (fun j _ => hr j)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (Fintype.card J : ℝ) ≤ a by unfold a; simp)
    (div_pos hε ha).le).trans_eq (mul_div_cancel₀ _ ha.ne')

def Family.out (r : Family A δ ta H x) (w : X × r.U) (j : J × Fin q) : 𝓞 K :=
  ((r.packet j.1).y (w.1,r.proj j.1 w.2)).coeff j.2

omit [NumberField K] in
theorem Family.typed (r : Family A δ ta H x) : (A.prod r.E).Typed I r.out := by
  intro w w' h
  funext j
  unfold Family.out
  rw [(r.packet j.1).realizes.out_typed (x := (w.1,r.proj j.1 w.2))
    (x' := (w'.1,r.proj j.1 w'.2)) ⟨h.1,(r.projects j.1).1 h.2⟩]

variable [Fintype J] {v : FinPlace K} {κ T : ℝ} {F : Type} [Fintype F]
    (R : F → Row K X A)

def Family.price (r : Family A δ ta H x) (L : ScaledModel v κ)
    (markers : Test K A) {N : Type} [Fintype N] (b : N → Request K (J × Fin q) I) :
    Asymptotic L.U :=
  ((markers.read L).left (fun _ => r.E) ⊔
    (queries b r.typed).read L ⊔ r.C.read L.series 1).cost - (r.C.read L.series 1).cost

set_option maxHeartbeats 650000 in
omit [Fintype J] in
theorem family_difference {x' : J → LeafPath t → X × Digits R → BatchRing K q δ}
    (r : Family A δ ta H x) (r' : Family (A.prod (tags R)) δ ta H x')
    (L : ScaledModel v κ) (hH : 0 ≤ H) (hT : 3 ^ t.height * H ≤ T)
    (c : LeafPath t → 𝓞 K)
    (noise : J → LeafPath t → Digits R → BatchRing K q δ)
    (hx : ∀ j l w d, x' j l (w,d) = BatchRing.scalar (c l) * x j l w + noise j l d)
    (W : World L.series) (w : W.Val (fun _ => (X × Digits R) × (r.U × r'.U)))
    (h₁ : W.Sees (r.C.read L.series 1) (fun i a => ((w i a).1.1,(w i a).2.1)))
    (h₂ : W.Sees (r'.C.read L.series 1) (fun i a => ((w i a).1,(w i a).2.2)))
    (hd : ∀ l, W.Has (Probe.tap (up T) : Probe L.series (R l).I _)
      (fun i a => (w i a).1.2 l : W.Val (fun _ => (R l).Digit)))
    (j : J × Fin q) :
    W.At (up H) (fun i a => r'.out ((w i a).1,(w i a).2.2) j -
      (∏ l, c l) * r.out ((w i a).1.1,(w i a).2.1) j : W.Val (fun _ => 𝓞 K)) := by
  have hall : W.At (up T) (fun i a => (w i a).1.2 : W.Val (fun _ => Digits R)) :=
    World.at_pi.mpr fun l => (World.has_tap.mp (hd l)).2
  have ho := (r.packet j.1).realizes.recover_literal (r'.packet j.1).realizes
    zero_le_one zero_le_one ((r.projects j.1).2 L.series 1 W _ h₁)
    ((r'.projects j.1).2 L.series 1 W _ h₂) hH (by simp) (by simp) hT
    (fun l => BatchRing.scalar (c l)) (by
      intro l
      apply (hall.map fun _ => noise j.1 l).congr
      exact .of_forall fun i => funext fun ω => by
        rw [hx j.1 l (w i ω).1.1 (w i ω).1.2,add_sub_cancel_left])
  rw [← map_prod] at ho
  simpa only [Family.out,BatchRing.sub_coeff,BatchRing.scalar_mul_coeff] using!
    ho.map (fun _ u => u.coeff j.2)

set_option maxHeartbeats 650000 in
theorem sends_family {x' : J → LeafPath t → X × Digits R → BatchRing K q δ}
    (r : Family A δ ta H x) (r' : Family (A.prod (tags R)) δ ta H x')
    (L : ScaledModel v κ) (hH : 0 ≤ H) (hT : 3 ^ t.height * H ≤ T)
    (c : LeafPath t → 𝓞 K) (hp : ∀ l, c l ∣ (v.resPrime.val : 𝓞 K))
    (noise : J → LeafPath t → Digits R → BatchRing K q δ)
    (hx : ∀ j l w d, x' j l (w,d) = BatchRing.scalar (c l) * x j l w + noise j l d)
    {N : Type} [Fintype N] (b : N → Request K (J × Fin q) I)
    (hm : ∀ i, (b i).m = 0 ∨ v.resPrime.val.Coprime (b i).m) (hh : ∀ i, (b i).h ≤ H) :
    Sends R (L := L) r.C r'.C 1 1 T
      ((queries b r.typed).read L) ((queries b r'.typed).read L) := by
  have hc : (∏ l, c l) ∣ (v.resPrime.val : 𝓞 K) ^ Fintype.card (LeafPath t) := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      Finset.prod_dvd_prod_of_dvd (s := Finset.univ) c (fun _ => (v.resPrime.val : 𝓞 K))
        (fun l _ => hp l)
  refine sends_queries R _ _ b v.resPrime.property.pos hc hm hh ?_
  exact family_difference R r r' L hH hT c noise hx

variable {k : ℕ} (δ : 𝓞 K) (ta : TreeAngle t η I)
    (idx : J → LeafPath t → Fin k → F)
    (B : J → LeafPath t → Matrix (Fin q) (Fin k) (𝓞 K))

set_option maxHeartbeats 850000 in
/-- Uniform positive-scale comparison with nominal band lengths.
The error has three contributions, from the two auxiliary chains,
restoring the old windows, and rounding the periods. The leaves
in a packet use the same multipliers as those of every other packet. -/
theorem packets_period {M ε : ℝ} (hM : 0 < M) (hT : 0 ≤ T) (hH : 0 ≤ H)
    (hdepth : 3 ^ t.height * H ≤ T) (hε : 0 < ε)
    (hg : ∀ l, (R l).Good v κ T M) (he : v.e = 1) (hf : v.f = 1)
    (hi : ∀ l, independent (R l) v)
    (hI : ∀ j l u, (R (idx j l u)).I = ta.leafSec l)
    (c : LeafPath t → 𝓞 K) (hc : ∀ j l u, (R (idx j l u)).c = c l)
    (hp : ∀ l, c l ∣ (v.resPrime.val : 𝓞 K)) :
    ∃ (r : Family A δ ta H (fun j => input δ R (idx j) (B j)))
      (r' : Family (A.prod (tags R)) δ ta H (fun j => enlargedInput δ R (idx j) (B j))),
      r.C.err + r'.C.err ≤ ε ∧
      ∀ (L : ScaledModel v κ) [L.WindowLaws] (N : Type) [Fintype N]
        (b : N → Request K (J × Fin q) I),
      (∀ j, (b j).m = 0 ∨ v.resPrime.val.Coprime (b j).m) →
      (∀ j, (b j).h ≤ H) →
      ∀ (len : ∀ l, Fin (R l).k → ℕ → ℝ) (ρ : ℝ),
      (∀ l j, ∑ i ∈ (R l).s j, len l j i ≤ log (v.resPrime.val : ℝ) + ρ) →
      r.price L (before R T) b + Asymptotic.const L.U (debit R T len) ≤
        r'.price L (afterStep R T) b + Asymptotic.const L.U
          (ε + restoration R (κ * log (v.resPrime.val : ℝ) / M) +
            ∑ l, (R l).I.mass * T * ((R l).k * ρ)) := by
  obtain ⟨r, hr⟩ := family_exists (ta := ta)
    (fun j => input_typed δ R (idx j) (B j) ta (hI j)) hH (half_pos hε)
  obtain ⟨r', hr'⟩ := family_exists (ta := ta)
    (fun j => enlargedInput_typed δ R (idx j) (B j) ta (hI j)) hH (half_pos hε)
  have he' : r.C.err + r'.C.err ≤ ε := by linarith
  refine ⟨r,r',he',?_⟩
  intro L hL N hN b hm hh len ρ hlen
  have hs := sends_family R r r' L hH hdepth c hp (fun j => digitInput δ R (idx j) (B j))
    (fun j => input_eq δ R (idx j) (B j) c (hc j)) b hm hh
  have h := warm_shadows R hM hT hg he hf zero_le_one zero_le_one hs
  rw [one_mul, one_mul, ← sub_add_eq_add_sub] at h
  have hcap := Asymptotic.const_le (u := L.U) |>.mpr (debit_le R hg hf hi hT hlen)
  rw [map_add] at hcap
  refine (add_le_add le_rfl hcap).trans ?_
  rw [← add_assoc, map_add, ← add_assoc]
  exact add_le_add (h.trans
    (add_le_add le_rfl (Asymptotic.const_le.mpr (add_le_add he' le_rfl)))) le_rfl

end TwoBand.Calibration.Period
