import TwoBand.Calibration.LevelSequence
import TwoBand.Calibration.LevelBounds

/-!
The array for a packet has one pattern family per leaf and Galois
automorphism. Every coordinate at a leaf receives the same singleton
when that leaf is selected. One symbol and candidate per level suffice.
-/
noncomputable section
set_option autoImplicit false

namespace TwoBand.Calibration.Period.Schedule

open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Profile
open scoped Classical

variable {K Y : Type} [Field K] [NumberField K]
    {k e L J : ℕ} {u v τ ξ C θ δ W G ε C₀ : ℝ} {bad : Finset ℕ}
    {tree : GateTree} {A : LeafPath tree × Fin e → ℕ → Finset Band}
    {σ : Fin e ≃ Gal(K/ℚ)}
    (U : Assembly A k L J bad (fun a => runAut (σ a.2)) σ θ δ u v τ ξ W G ε C₀)
    (leaf : Y → LeafPath tree) (shift : LeafPath tree → ℝ)
    (candidate : Fin L → Fin J) (symbol : Fin L → Fin (k+1))

def atLevel (l : Fin L) : Route U Y where
  level := l
  candidate := candidate l
  symbol := symbol l
  source y i := (leaf y,i)
  shift y := shift (leaf y)
  offset a := shift a.1

def program : List (Route U Y) :=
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

/-- At each level the ordered list uses exactly the integer multipliers
for this leaf, with every other run acting by one. -/
theorem leaf_product (l : Fin L) (y : Y) :
    let r := atLevel U leaf shift candidate symbol l
    ∃ z : ℤ, (r.finalPrime.v.resPrime.val : 𝓞 K) *
      (r.order.map (U.mult (fun f => leaf y = f.1))).prod = (z : 𝓞 K) := by
  intro r
  have he : (fun f => r.active f y) = (fun f => leaf y = f.1) :=
    funext fun f => propext (active_iff U leaf shift candidate symbol l y f)
  rw [← he]
  exact r.order_product y

variable [Fintype Y]

set_option maxHeartbeats 1500000 in
/-- Uniform in the pricing system and output tests. The remaining
growth condition AllSizes concerns the actual sequence of inputs,
not the existence of the schedule or its period covers. -/
theorem packet_levels [IsGalois ℚ K] [Fintype Z] {q : ℕ} [NeZero q]
    (a : MarkerState K Y) (hL : 0 < L)
    (hraw : ∀ y, (a.R y).n = 0)
    (hsectors : ∀ j b d, (a.R (idx j b d)).I = ta.leafSec b)
    (hleaf : ∀ j b d, leaf (idx j b d) = b)
    (hshift : ∀ b, ShiftOK C G ε (shift b))
    (hcap : T ≤ exp (G/2) * min (u / 2 / e) (periods (lp K bad) U.Z.p 0))
    (hr : 2 * ε * (roundingUnits A k e : ℝ) ≤ err G)
    (hs : Route.AllSizes T m D₁ D₂ (program U leaf shift candidate symbol) a)
    (d : 𝓞 K) (B : Z → LeafPath tree → Matrix (Fin q) (Fin n) (𝓞 K))
    {H : ℝ} (hH : 0 ≤ H) (hdepth : 3 ^ tree.height * H ≤ T) (hm : 0 < m) :
    let xs := program U leaf shift candidate symbol
    let a₁ := Route.startAt xs a
    let a₂ := Route.finishAt xs a
    Disjoint (Route.visits xs) bad ∧
    Route.costSteps xs ≤ L * (Fintype.card (LeafPath tree × Fin e) * k * e + 1) ∧
    ∃ (r₁ : Original a₁.R d ta idx B H) (r₂ : Original a₂.R d ta idx B H),
      ∀ (sys : System K) (N : Type) [Fintype N] (b : N → Output K (Z × Fin q)),
        (∀ i p, p ∈ Route.visits xs → (b i).Good p) → (∀ i, (b i).h ≤ H) →
        normalized a₁.R d ta idx B r₁ sys T m b - Route.costSteps xs * loss D₁ D₂ err G ≤
          normalized a₂.R d ta idx B r₂ sys T m b := by
  intro xs a₁ a₂
  have hlen : xs.length = L := program_length _ _ _ _ _
  have hne : xs ≠ [] := by intro hx; rw [hx,List.length_nil] at hlen; omega
  have hT : 0 ≤ T := (mul_nonneg (by positivity) hH).trans hdepth
  have he := U.Z.placed.margin
  have hρ : 0 ≤ err G := le_trans (by positivity) hr
  refine ⟨Route.visits_ok _,(Route.costSteps_le xs).trans_eq (by rw [hlen]),?_⟩
  apply Route.compare xs a hne (program_descending _ _ _ _ _) (C := C) _
    hraw hsectors _ hs d B hH hdepth hm hρ
  · intro x hx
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
        ((min_le_left _ _).trans (U.run_lower b)) (exp_pos _).le)
  · intro x hx
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨fun f b => b = f.1,fun f j b i =>
      (active_iff U leaf shift candidate symbol l _ f).trans (by rw [hleaf])⟩

end TwoBand.Calibration.Period.Schedule
