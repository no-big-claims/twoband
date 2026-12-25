import TwoBand.Calibration.SweepCost
import OAI.NumberTheory.Beal.JetBounds.Separation

/-!
# Layer deductions for a sweep (§7.5)

A slot of order `k+1` supplies all preceding orders. Taking the supremum of
the remaining strips at each order counts every requested layer even when
the heights are unordered. This also handles distinct bands at one embedding.
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.SweepCost

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open TwoBand.Jets NumberField Filter
open scoped BigOperators Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {I : Sector} {P : Prism p K} {b : Budget p}
  {α : Type*} {S : Finset α} {m j : ℕ}

section Unramified
variable (T : Frame L P b) (hu : ‖(discr K : ℂ_[p])‖ = 1)
  (hm : m ≤ b.shifts) (hj : 2 * j ≤ b.n)
include hu hm hj

/-- Different embeddings add at every order supported by the frame. -/
theorem additive_unramified (I : Sector) (g : Strip b) :
    (Finset.univ.sup fun σ : K →+* ℂ_[p] => T.jet I (m, σ) j g).cap =
      ∑ σ, (T.jet I (m, σ) j g).cap := by
  let _ : LinearOrder (K →+* ℂ_[p]) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨D, hd⟩ := g.exists_on
  let f (σ : K →+* ℂ_[p]) := (m, σ)
  let q := fun _ : K →+* ℂ_[p] => j
  have hc : wContacts P q Finset.univ f = 0 := by
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ hτ => ?_
    rw [Prism.w, P.contact_unram hu m (Finset.mem_filter.mp hτ).2.ne',
      Real.log_one, neg_zero, zero_div, mul_zero]
  have hg : g.High D (wContacts P q Finset.univ f) := by
    rw [hc]
    exact ⟨hd, fun r hr => mul_nonneg (D.mem_pos hr).le (g.nonneg _)⟩
  have hinj : Function.Injective f := fun _ _ he => congrArg Prod.snd he
  have he := cap_jointMixed T I (σ := f) (q := q) (S := Finset.univ)
    (fun _ _ => hm) hinj.injOn (fun _ _ => hj) hg
  rw [hc, mul_zero, sub_zero, Finset.sum_mul] at he
  exact he.trans (Finset.sum_congr rfl fun σ _ =>
    (cap_jet' T I (s := (m, σ)) hm hj g).symm)

/-- Disjoint pieces at each embedding and arbitrary subprobes of the
specified order contribute additively. -/
theorem additive_slots (σ : α → (K →+* ℂ_[p])) (g : α → Strip b)
    (A : α → BProbe L I T.X)
    (hle : ∀ i ∈ S, A i ≤ T.jet I (m,σ i) j (g i))
    (hd : (S : Set α).Pairwise fun i k => σ i = σ k → Disjoint (g i) (g k)) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  refine additive_fiberwise A σ (fun v => T.jet I (m,v) j (S.sup g))
    (fun i hi => (hle i hi).trans (T.jet_mono I _ _ (Finset.le_sup hi)))
    (additive_unramified T hu hm hj I _) ?_
  refine fun _ => T.additive_split g A ?_ ?_
  · exact fun i hi => (hle i (Finset.mem_filter.mp hi).1).trans (T.jet_le I _ _ _)
  · intro i hi k hk hik
    obtain ⟨him, hie⟩ := Finset.mem_filter.mp hi
    obtain ⟨hkm, hke⟩ := Finset.mem_filter.mp hk
    exact hd him hkm hik (hie.trans hke.symm)

end Unramified


variable (T : Frame L P b)

/-- Nesting the strips by taking tail suprema preserves all the information
at the original orders, and thus gives a lower bound even for unordered heights. -/
theorem layered_lower {s : Slot p K} (hs : s.1 ≤ b.shifts) (hj : 2 * j ≤ b.n)
    (f : ℕ → Strip b) :
    ∑ k ∈ Finset.range j, (f k).area ≤ (layered T I s j f).cap := by
  let F (k : ℕ) := ((Finset.range j).filter (k ≤ ·)).sup f
  have ha (k : ℕ) (_ : k + 1 < j) : F (k + 1) ≤ F k := by
    refine Finset.sup_mono ?_
    intro l hl
    obtain ⟨hl, h⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hl, by omega⟩
  refine le_trans ?_ (cap_mono (P := layered T I s j F) ?_)
  · rw [cap_layered T I hs j hj F ha]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← T.cap_one I hs, ← T.cap_one I hs]
    exact cap_mono (T.jet_mono I s 1 (Finset.le_sup (Finset.mem_filter.mpr ⟨hk, le_rfl⟩)))
  · refine Finset.sup_le fun k _ => ?_
    unfold F
    rw [through_sup _ (T.jet_sup I _ _) (T.jet_bot I _ _)]
    refine Finset.sup_le fun l hl => ?_
    obtain ⟨hl, hkl⟩ := Finset.mem_filter.mp hl
    exact le_trans (jet_mono_order T I s (Nat.succ_le_succ hkl)
      (by have := Finset.mem_range.mp hl; omega) (f l))
      (Finset.le_sup (f := fun a => T.jet I s (a + 1) (f a)) hl)

/-- Count every supplied layer at every embedding, including arbitrary
unequal thicknesses and multiple disjoint sectors of the same embedding. -/
theorem layer_credit (hu : ‖(discr K : ℂ_[p])‖ = 1) (hm : m ≤ b.shifts)
    (hj : 2 * j ≤ b.n) (σ : α → (K →+* ℂ_[p])) (g : α → Strip b)
    (f : α → ℕ → Strip b) (hle : ∀ i ∈ S, ∀ k < j, f i k ≤ g i)
    (hd : (S : Set α).Pairwise fun i k => σ i = σ k → Disjoint (g i) (g k))
    {A : BProbe L I T.X} (h : ∀ i ∈ S, ∀ k < j, T.jet I (m,σ i) (k+1) (f i k) ≤ A) :
    ∑ i ∈ S, ∑ k ∈ Finset.range j, (f i k).area ≤ A.cap := by
  let B i := layered T I (m,σ i) j (f i)
  have he (i) (hi : i ∈ S) : B i ≤ T.jet I (m,σ i) j (g i) := by
    refine Finset.sup_le fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    exact (jet_mono_order T I _ hk' (by omega) _).trans (T.jet_mono I _ _ (hle i hi k hk'))
  have hb : S.sup B ≤ A := Finset.sup_le fun i hi =>
    Finset.sup_le fun k hk => h i hi k (Finset.mem_range.mp hk)
  refine le_trans ?_ (cap_mono hb)
  rw [additive_slots T hu hm hj σ g B he hd]
  exact Finset.sum_le_sum fun i _ => layered_lower T (s := (m,σ i)) hm hj (f i)

end TwoBand.Calibration.SweepCost
