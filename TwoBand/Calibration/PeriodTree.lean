import TwoBand.Calibration.PeriodInputs
import TwoBand.Calibration.PeriodOutputs

/-!
One period step with actual shadows and leaf matrices. We choose both
shadow chains *before* the model, number of taps, depths and linear maps.
The resulting comparison is in the positive-scale model.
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

variable {K : Type} [Field K] [NumberField K]
    {I : Sector} {t : GateTree} {η : ℝ} {q : ℕ} [NeZero q]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}

structure Run (A : Env X) (δ : 𝓞 K) (ta : TreeAngle t η I)
    (H : ℝ) (x : LeafPath t → X → BatchRing K q δ) where
  U : Type
  [finite : Finite U]
  [nonempty : Nonempty U]
  E : Env U
  C : ShadowChain A U E
  y : X × U → BatchRing K q δ
  realizes : IsTreeShadow A δ ta H x C y

attribute [instance] Run.finite Run.nonempty

variable {δ : 𝓞 K} {ta : TreeAngle t η I} {H : ℝ}
    {x : LeafPath t → X → BatchRing K q δ}

theorem run_exists (hx : ∀ l, A.Typed (ta.leafSec l) (x l)) (hH : 0 ≤ H)
    {ε : ℝ} (hε : 0 < ε) : ∃ r : Run A δ ta H x, r.C.err ≤ ε := by
  let β := RingOfIntegers.basis K
  let f (z : LeafPath t × X × Fin q × Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :=
    |(β.equivFun ((x z.1 z.2.1).coeff z.2.2.1) z.2.2.2 : ℝ)|
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  have hb : ∀ l w j i, |(β.equivFun ((x l w).coeff j) i : ℝ)| ≤ exp (max B 0) := by
    intro l w j i
    exact (hB (Set.mem_range_self (f := f) (l,w,j,i))).trans
      ((le_max_left B 0).trans (by linarith [Real.add_one_le_exp (max B 0)]))
  obtain ⟨_,_,U,hf,hn,E,C,y,hy,he,_⟩ := lem_C1_shadow A β δ ta x hx hH hε
    (Y := fun _ => max B 0) (fun _ => le_max_right _ _) hb
  exact ⟨⟨U,E,C,y,hy⟩,he⟩

variable {v : FinPlace K} {κ : ℝ}

def Run.price (r : Run A δ ta H x) (L : ScaledModel v κ)
    (markers : Test K A) {N : Type} [Fintype N] (b : N → Request K (Fin q) I) :
    Asymptotic L.U :=
  ((markers.read L).left (fun _ => r.E) ⊔
    (queries b (r.realizes.out_typed.post BatchRing.coeff)).read L ⊔
    r.C.read L.series 1).cost - (r.C.read L.series 1).cost

variable {F : Type} [Fintype F] {k : ℕ} [NeZero k]
    (δ : 𝓞 K) (ta : TreeAngle t η I) (R : F → Row K X A)
    (idx : LeafPath t → Fin k → F) (B : LeafPath t → Matrix (Fin q) (Fin k) (𝓞 K))

set_option maxHeartbeats 650000 in
/-- Uniform in the lab and output tests. The cost on each side has its
own shadow background subtracted. Only static marker and matrix data
are needed to obtain the shadow chains and the price comparison. -/
theorem matrix_period {M T ε : ℝ} (hM : 0 < M) (hT : 0 ≤ T) (hH : 0 ≤ H)
    (hdepth : 3 ^ t.height * H ≤ T) (hε : 0 < ε)
    (hg : ∀ l, (R l).Good v κ T M) (he : v.e = 1) (hf : v.f = 1)
    (hI : ∀ l j, (R (idx l j)).I = ta.leafSec l)
    (c : LeafPath t → 𝓞 K) (hc : ∀ l j, (R (idx l j)).c = c l) :
    ∃ (r : Run A δ ta H (input δ R idx B))
      (r' : Run (A.prod (tags R)) δ ta H (enlargedInput δ R idx B)),
      r.C.err + r'.C.err ≤ ε ∧
      ∀ (L : ScaledModel v κ) [L.WindowLaws] (N : Type) [Fintype N]
        (b : N → Request K (Fin q) I),
      (∀ j, (b j).m = 0 ∨ v.resPrime.val.Coprime (b j).m) →
      (∀ j, (b j).h ≤ H) →
      r.price L (before R T) b + Asymptotic.const L.U (capacity R T) ≤
        r'.price L (afterStep R T) b + Asymptotic.const L.U
          (ε + restoration R (κ * log (v.resPrime.val : ℝ) / M)) := by
  obtain ⟨r, hr⟩ := run_exists (ta := ta) (input_typed δ R idx B ta hI) hH (half_pos hε)
  obtain ⟨r', hr'⟩ := run_exists (ta := ta) (enlargedInput_typed δ R idx B ta hI) hH (half_pos hε)
  have he' : r.C.err + r'.C.err ≤ ε := by linarith
  have hp (l : LeafPath t) : c l ∣ (v.resPrime.val : 𝓞 K) := by
    rw [← hc l 0]
    exact (hg _).hdiv
  refine ⟨r,r',he',?_⟩
  intro L hL N hN b hm hh
  have hs := sends_tree (S := L) R r.realizes r'.realizes zero_le_one zero_le_one
    hH (by simp) (by simp) hdepth c hp (digitInput δ R idx B) (input_eq δ R idx B c hc)
    b hm hh
  have h := warm_shadows R hM hT hg he hf zero_le_one zero_le_one hs
  rw [one_mul, one_mul] at h
  unfold Run.price
  rw [sub_add_eq_add_sub]
  exact h.trans (add_le_add le_rfl (Asymptotic.const_le.mpr (add_le_add he' le_rfl)))

end TwoBand.Calibration.Period
