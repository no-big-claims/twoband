import TwoBand.Calibration.CorrectedSequence
import TwoBand.Calibration.LevelBounds

/-!
The corrected packet array assigns one pattern family to each leaf and
Galois automorphism. The same factors act on all coordinates of a leaf.
Each level uses one symbol and one candidate. Its auxiliary multipliers
are removed by exact division before advancing to the next level.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule.CorrectedRoute

open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open scoped Classical

variable {K Y : Type} [Field K] [NumberField K]
    {k e L J M R : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : CorrectedAssembly A k L J bad (fun a => runAut (σ a.2)) σ M R C₀ θ δ u v τ ξ W G ε)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))

def atLevel (l : Fin L) : CorrectedRoute U Y where
  level := l
  candidate := candidate l
  symbol := symbol l
  source y i := (leaf y,i)
  shift y := shift (leaf y)
  offset a := shift a.1

def program : List (CorrectedRoute U Y) :=
  ((univ : Finset (Fin L)).sort (· ≥ ·)).map (atLevel U leaf shift candidate symbol)

lemma program_length : (program U leaf shift candidate symbol).length = L := by
  rw [program,List.length_map,length_sort,card_univ,Fintype.card_fin]

lemma program_descending :
    (program U leaf shift candidate symbol).Pairwise (fun a b => b.level < a.level) := by
  rw [program,List.pairwise_map]
  have hn : ((univ : Finset (Fin L)).sort (· ≥ ·)).Pairwise (· ≠ ·) :=
    sort_nodup _ _
  exact ((pairwise_sort _ _).and hn).imp fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)

variable {Z : Type} {I : Sector} {η : ℝ} {n : ℕ} {ta : TreeAngle tree η I}
    {idx : Z → LeafPath tree → Fin n → Y} {T m : ℝ} {D₁ D₂ : Polynomial ℝ} {err : ℝ → ℝ}

theorem active_iff (l : Fin L) (y : Y) (f : LeafPath tree × Fin e) :
    (atLevel U leaf shift candidate symbol l).active f y ↔ leaf y = f.1 := by
  change (∃ i : Fin e, (leaf y,i) = f) ↔ _
  exact ⟨fun ⟨_,h⟩ => congrArg Prod.fst h, fun h => ⟨f.2, Prod.ext h rfl⟩⟩

/-- The full product at a leaf is the correction times a signed integer.
The absolute value of this integer is precisely the product of the
completion prime and one prime for each active run. -/
theorem leaf_product (l : Fin L) (y : Y) :
    let r := atLevel U leaf shift candidate symbol l
    let mask : LeafPath tree × Fin e → Prop := fun f => leaf y = f.1
    ∃ z : ℤ, z.natAbs = U.primeProduct (symbol l) mask ∧
      (r.finalPrime.v.resPrime.val : 𝓞 K) * (r.order.map (U.mult mask)).prod =
        (r.factor y : 𝓞 K) * (z : 𝓞 K) := by
  intro r mask
  have he : (fun f => r.active f y) = mask :=
    funext fun f => propext (active_iff U leaf shift candidate symbol l y f)
  rw [← he]
  exact (U.ordered_level l (symbol l)).choose_spec.2.2.2.2 _

/-- Scalar margins control every selected candidate and every singleton
without additional dependence on auxiliary factors. -/
theorem program_bounds
    (hshift : ∀ b, ShiftOK C G ε (shift b)) (hT : 0 ≤ T)
    (hcap : T ≤ exp (G/2) * min (u / 2 / e) (periods Fresh.weight U.Z.p 0))
    (hr : 2 * ε * (roundingUnits A k e : ℝ) ≤ err G) :
    ∀ x ∈ program U leaf shift candidate symbol, x.Bounds C T err := by
  have he := U.Z.placed.margin
  intro x hx
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
  let f : LeafPath tree × Fin e := ⟨Classical.choice (LeafPath.nonempty tree),⟨0,U.Z.placed.degree⟩⟩
  have h₁ : (1 : ℝ) ≤ (roundingUnits A k e : ℝ) := by
    exact_mod_cast ((roundingUnits_le (A := A) (k := k) (e := e)).mp le_rfl).1
  have hs' := Nat.le_of_lt_succ (symbol l).isLt
  refine ⟨fun y => hshift (leaf y),fun f => hshift f.1,?_,
    (le_mul_of_one_le_right (by positivity) h₁).trans hr,hT,?_,?_⟩
  · exact fun y i => (U.Z.actual.amount_le (leaf y,i) hs' he.le).trans hr
  · have hp := (U.Z.P f).period_le hs'
    rw [periods_at _ _ (symbol l)] at hp
    exact hcap.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hp) (exp_pos _).le)
  · exact fun b => hcap.trans (mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans ((U.Z.runs b.1 b.2.val b.2.isLt).trans (U.window b).1)) (exp_pos _).le)

theorem program_masks (hleaf : ∀ j b d, leaf (idx j b d) = b) :
    ∀ x ∈ program U leaf shift candidate symbol, ∃ action : LeafPath tree × Fin e → LeafPath tree → Prop,
      ∀ f j b d, x.active f (idx j b d) ↔ action f b := by
  intro x hx
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨fun f b => b = f.1,fun f j b i =>
    (active_iff U leaf shift candidate symbol l _ f).trans (by rw [hleaf])⟩

set_option maxHeartbeats 1500000 in
/-- The same pair of shadows works for every pricing system and output
test allowing cancellation of the actual visited scalars. The size bounds
refer to the successive inputs after each level's exact division. -/
theorem corrected_packet_levels [Fintype Y] [IsGalois ℚ K] [Fintype Z] {q : ℕ} [NeZero q]
    (a : MarkerState K Y) (hL : 0 < L)
    (hraw : ∀ y, (a.R y).n = 0)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (hleaf : ∀ j b d, leaf (idx j b d) = b)
    (hshift : ∀ b, ShiftOK C G ε (shift b))
    (hcap : T ≤ exp (G/2) * min (u / 2 / e) (periods Fresh.weight U.Z.p 0))
    (hr : 2 * ε * (roundingUnits A k e : ℝ) ≤ err G)
    (hs : AllSizes T m D₁ D₂ (program U leaf shift candidate symbol) a)
    (d : 𝓞 K) (B : Z → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    {H : ℝ} (hH : 0 ≤ H) (hdepth : 3 ^ tree.height * H ≤ T) (hm : 0 < m) :
    let xs := program U leaf shift candidate symbol
    let a₂ := finishAt xs a
    costSteps xs ≤ L * (Fintype.card (LeafPath tree × Fin e) * k * e + 1) ∧
    ∃ (r₁ : Original a.R d ta idx B H) (r₂ : Original a₂.R d ta idx B H),
      ∀ (sys : System K) (N : Type) [Fintype N] (b : N → Output K (Z × Fin q)),
        (∀ i p, p ∈ visits xs → (b i).Good p) → (∀ i, (b i).h ≤ H) →
        normalized a.R d ta idx B r₁ sys T m b - costSteps xs * loss D₁ D₂ err G ≤
          normalized a₂.R d ta idx B r₂ sys T m b := by
  intro xs a₂
  have hlen : xs.length = L := program_length _ _ _ _ _
  have hne : xs ≠ [] := by intro hx; rw [hx,List.length_nil] at hlen; omega
  have hT : 0 ≤ T := (mul_nonneg (by positivity) hH).trans hdepth
  have he := U.Z.placed.margin
  have hρ : 0 ≤ err G := le_trans (by positivity) hr
  refine ⟨(costSteps_le xs).trans_eq (by rw [hlen]),?_⟩
  exact compare xs a hne (program_descending _ _ _ _ _)
    (program_bounds _ _ _ _ _ hshift hT hcap hr) hraw hsectors
    (program_masks _ _ _ _ _ hleaf) hs d B hH hdepth hm hρ

end TwoBand.Calibration.Period.Schedule.CorrectedRoute
